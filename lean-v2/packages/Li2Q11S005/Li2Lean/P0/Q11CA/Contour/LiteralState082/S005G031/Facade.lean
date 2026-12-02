/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.Edges08_08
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

def q11EdgeS005G031082PE : List EV := [q11EdgeS005G031082P00, q11EdgeS005G031082P01, q11EdgeS005G031082P02, q11EdgeS005G031082P03, q11EdgeS005G031082P04, q11EdgeS005G031082P05, q11EdgeS005G031082P06, q11EdgeS005G031082P07, q11EdgeS005G031082P08]
def q11EdgeS005G031082FE : List EV := [q11EdgeS005G031082F00, q11EdgeS005G031082F01, q11EdgeS005G031082F02, q11EdgeS005G031082F03, q11EdgeS005G031082F04]
theorem q11EdgeS005G031082PE_exact : q11PEdges q11EdgeS005G031082X q11EdgeS005G031082Y = q11EdgeS005G031082PE := by
  change [edge (q11EdgeS005G031082X - pinnedEdge 0) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 1) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 2) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 3) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 4) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 5) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 6) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 7) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X - pinnedEdge 8) q11EdgeS005G031082Y] = q11EdgeS005G031082PE
  rw [q11EdgeS005G031082P00_exact, q11EdgeS005G031082P01_exact, q11EdgeS005G031082P02_exact, q11EdgeS005G031082P03_exact, q11EdgeS005G031082P04_exact, q11EdgeS005G031082P05_exact, q11EdgeS005G031082P06_exact, q11EdgeS005G031082P07_exact, q11EdgeS005G031082P08_exact]
  rfl
theorem q11EdgeS005G031082FE_exact : q11FEdges q11EdgeS005G031082X q11EdgeS005G031082Y = q11EdgeS005G031082FE := by
  change [edge (q11EdgeS005G031082X + frequencyEdge 0) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X + frequencyEdge 1) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X + frequencyEdge 2) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X + frequencyEdge 3) q11EdgeS005G031082Y, edge (q11EdgeS005G031082X + frequencyEdge 4) q11EdgeS005G031082Y] = q11EdgeS005G031082FE
  rw [q11EdgeS005G031082F00_exact, q11EdgeS005G031082F01_exact, q11EdgeS005G031082F02_exact, q11EdgeS005G031082F03_exact, q11EdgeS005G031082F04_exact]
  rfl
def q11EdgeS005G031082W : QI := ⟨((-22498154909596764269409037018326042327928037273109 : Rat) / 15278194051214037210890240000000000000000000000000), ((-16873616178563330382969543331131070805094973755077 : Rat) / 11458645538410527908167680000000000000000000000000)⟩
def q11EdgeS005G031082D : QI := ⟨((570083716868364404688618304397471686352073759 : Rat) / 250317931335090785663225692160000000000000000), ((570083717444476789333023720218305359822589911 : Rat) / 250317931335090785663225692160000000000000000)⟩
theorem q11EdgeS005G031082WCore_exact : q11WIcore q11EdgeS005G031082X q11EdgeS005G031082PE q11EdgeS005G031082FE q11EdgeS005G031082E0 q11EdgeS005G031082E2 q11LiteralS005G031082FS48 = q11EdgeS005G031082W := by
  exact q11WICore082_exact q11EdgeS005G031082X q11EdgeS005G031082PE q11EdgeS005G031082FE q11EdgeS005G031082E0 q11EdgeS005G031082E2 q11LiteralS005G031082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G031082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G031082X = (Li2Lean.P0.Q11Data.N3.frac (-18456321075330626639) (455325664616049445000)) := by unfold q11EdgeS005G031082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G031082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (226498880839) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (226498880841) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G031082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (300577194459) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (9393037327) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G031082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (356406911135) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (356406911137) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G031082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (197002205387) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (394004410785) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G031082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (414253466263) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (414253466265) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G031082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (418340621357) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (26146288835) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G031082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (203745606439) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (50936401611) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G031082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (191430264937) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (47857566235) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G031082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (172748454321) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (345496908645) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G031082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-322305041077) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-161152520537) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G031082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-276414379955) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-17275898747) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G031082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (482965376021) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (482965376033) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G031082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (842200161463) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1684400322973) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G031082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3202129909567) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1601064954789) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G031082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8541438877) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (17082877755) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G031082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-100429999885) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-100429999881) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G031082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-338874464963) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-21179654055) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G031082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((226498880839 : Int) * (1099511627776) - (345496908645) * (1099511627776)) * (549755813888) = (-59499013903) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (226498880839) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (345496908645) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-59499013903) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((226498880841 : Int) * (549755813888) - (172748454321) * (1099511627776)) * (1099511627776) = (-118998027801) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (226498880841) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (172748454321) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-118998027801) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-59499013903) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-118998027801) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((8541438877 : Int) * (1099511627776) - (-100429999881) * (274877906944)) * (1099511627776) = (134595755389) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (8541438877) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-100429999881) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (134595755389) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((17082877755 : Int) * (1099511627776) - (-100429999885) * (549755813888)) * (1099511627776) = (134595755395) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (17082877755) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-100429999885) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (134595755395) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (134595755389) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (134595755395) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-59499013903 : Int) * (1099511627776) + (134595755389) * (549755813888)) * (1099511627776) = (15597727583) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-59499013903) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (134595755389) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15597727583) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-118998027801 : Int) * (1099511627776) + (134595755395) * (1099511627776)) * (549755813888) = (7798863797) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-118998027801) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (134595755395) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7798863797) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15597727583) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (7798863797) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (29840222756277416427520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-18456321075330626639 : Int) * (157148464642155793327314923)) * (29840222756277416427520000000000000000000000000) = (-2900382519930869770508913094189090984886033797) * (455325664616049445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-18456321075330626639) (455325664616049445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2900382519930869770508913094189090984886033797) (29840222756277416427520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-18456321075330626639 : Int) * (1257187716482548928405104471)) * (238721782050219331420160000000000000000000000000) = (-23203060147363652406334505840045657646690602969) * (455325664616049445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-18456321075330626639) (455325664616049445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-23203060147363652406334505840045657646690602969) (238721782050219331420160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (455325664616049445000) := by decide +kernel
      have hN3W0077 : (-18456321075330626639 : Int) * 1 < (0 : Int) * (455325664616049445000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-18456321075330626639) (455325664616049445000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2900382519930869770508913094189090984886033797) (29840222756277416427520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-23203060147363652406334505840045657646690602969) (238721782050219331420160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0110 : ((-322305041077 : Int) * (549755813888) - (17082877755) * (1099511627776)) * (1099511627776) = (-356470796587) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-322305041077) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (17082877755) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-356470796587) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-161152520537 : Int) * (274877906944) - (8541438877) * (549755813888)) * (549755813888) = (-178235398291) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-161152520537) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (8541438877) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-178235398291) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-356470796587) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-178235398291) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (29840222756277416427520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (7460055689069354106880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-2900382519930869770508913094189090984886033797 : Int) * (1099511627776) + (-356470796587) * (29840222756277416427520000000000000000000000000)) * (7460055689069354106880000000000000000000000000) = (-3143707609052849596319015460035781924383129543) * (29840222756277416427520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-2900382519930869770508913094189090984886033797) (29840222756277416427520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-356470796587) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3143707609052849596319015460035781924383129543) (7460055689069354106880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-23203060147363652406334505840045657646690602969 : Int) * (549755813888) + (-178235398291) * (238721782050219331420160000000000000000000000000)) * (238721782050219331420160000000000000000000000000) = (-100598643476522300344609364786845889580284352969) * (238721782050219331420160000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-23203060147363652406334505840045657646690602969) (238721782050219331420160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-178235398291) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-100598643476522300344609364786845889580284352969) (238721782050219331420160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3143707609052849596319015460035781924383129543) (7460055689069354106880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-100598643476522300344609364786845889580284352969) (238721782050219331420160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (7460055689069354106880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (7460055689069354106880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-3143707609052849596319015460035781924383129543 : Int) * (2000000000000000000000) + (1693147180559945309417) * (7460055689069354106880000000000000000000000000)) * (7460055689069354106880000000000000000000000000) = (3171778519331128864465625154238848719861350457) * (7460055689069354106880000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-3143707609052849596319015460035781924383129543) (7460055689069354106880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3171778519331128864465625154238848719861350457) (7460055689069354106880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-100598643476522300344609364786845889580284352969 : Int) * (1000000000000000000000) + (846573590279972654709) * (238721782050219331420160000000000000000000000000)) * (238721782050219331420160000000000000000000000000) = (101496912631765010400618495760967400701249087031) * (238721782050219331420160000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-100598643476522300344609364786845889580284352969) (238721782050219331420160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (101496912631765010400618495760967400701249087031) (238721782050219331420160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3171778519331128864465625154238848719861350457) (7460055689069354106880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (101496912631765010400618495760967400701249087031) (238721782050219331420160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((226498880839 : Int) * (34359738368) - (9393037327) * (1099511627776)) * (1099511627776) = (-74078313625) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (226498880839) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (9393037327) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-74078313625) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((226498880841 : Int) * (1099511627776) - (300577194459) * (1099511627776)) * (549755813888) = (-37039156809) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (226498880841) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (300577194459) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-37039156809) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-74078313625) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-37039156809) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-74078313625)) * (824633720832000000000) = (-4148385563) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-74078313625) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-37039156809)) * (17179869184000000000000) = (-86424699221) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-37039156809) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)), (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((300577194459 : Int) * (1099511627776) - (356406911137) * (1099511627776)) * (549755813888) = (-27914858339) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (300577194459) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (356406911137) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-27914858339) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((9393037327 : Int) * (1099511627776) - (356406911135) * (34359738368)) * (1099511627776) = (-55829716671) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (9393037327) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (356406911135) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-55829716671) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-27914858339) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-55829716671) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-27914858339)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-27914858339) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-55829716671)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-55829716671) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((356406911135 : Int) * (1099511627776) - (394004410785) * (1099511627776)) * (549755813888) = (-18798749825) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (356406911135) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (394004410785) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-18798749825) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((356406911137 : Int) * (549755813888) - (197002205387) * (1099511627776)) * (1099511627776) = (-37597499637) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (356406911137) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (197002205387) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-37597499637) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-18798749825) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-37597499637) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (329853488332800000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-18798749825)) * (329853488332800000000) = (-3239480466786606229) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-18798749825) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3239480466786606229) (329853488332800000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-37597499637)) * (5497558138880000000000) = (-53991341094441643387) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-37597499637) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-53991341094441643387) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3239480466786606229) (329853488332800000000)), (Li2Lean.P0.Q11Data.N3.frac (-53991341094441643387) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0325 : ((197002205387 : Int) * (1099511627776) - (414253466265) * (549755813888)) * (1099511627776) = (-20249055491) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (197002205387) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (414253466265) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-20249055491) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((394004410785 : Int) * (1099511627776) - (414253466263) * (1099511627776)) * (549755813888) = (-10124527739) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (394004410785) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (414253466263) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-10124527739) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-20249055491) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-10124527739) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-20249055491)) * (412316860416000000000000) = (-4190322018337235148739) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-20249055491) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4190322018337235148739) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-10124527739)) * (206158430208000000000000) = (-2095161007823513199931) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-10124527739) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2095161007823513199931) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4190322018337235148739) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2095161007823513199931) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((414253466263 : Int) * (68719476736) - (26146288835) * (1099511627776)) * (1099511627776) = (-4087155097) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (414253466263) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (26146288835) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-4087155097) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((414253466265 : Int) * (1099511627776) - (418340621357) * (1099511627776)) * (274877906944) = (-1021788773) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (414253466265) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (418340621357) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1021788773) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4087155097) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1021788773) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-4087155097)) * (8246337208320000000000) = (-21323030795870867189) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4087155097) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-21323030795870867189) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-1021788773)) * (2061584302080000000000) = (-5330757692446362001) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1021788773) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-5330757692446362001) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21323030795870867189) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5330757692446362001) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((418340621357 : Int) * (137438953472) - (50936401611) * (1099511627776)) * (1099511627776) = (10849408469) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (418340621357) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (50936401611) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (10849408469) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((26146288835 : Int) * (549755813888) - (203745606439) * (68719476736)) * (549755813888) = (5424704241) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (26146288835) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (203745606439) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5424704241) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10849408469) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5424704241) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10849408469)) * (103079215104000000000000) = (872451943822538666039) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10849408469) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (872451943822538666039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5424704241)) * (17179869184000000000000) = (145408657477988297657) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5424704241) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (145408657477988297657) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (872451943822538666039) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (145408657477988297657) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((203745606439 : Int) * (137438953472) - (47857566235) * (549755813888)) * (549755813888) = (12315341499) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (203745606439) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (47857566235) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (12315341499) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((50936401611 : Int) * (549755813888) - (191430264937) * (137438953472)) * (549755813888) = (12315341507) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (50936401611) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (191430264937) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12315341507) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12315341499) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12315341507) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (12315341499)) * (17179869184000000000000) = (384854421839644886167) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12315341499) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (384854421839644886167) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (12315341507)) * (51539607552000000000000) = (1154563266268934658493) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12315341507) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1154563266268934658493) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (384854421839644886167) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1154563266268934658493) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((191430264937 : Int) * (1099511627776) - (345496908645) * (549755813888)) * (1099511627776) = (37363621229) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (191430264937) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (345496908645) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37363621229) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((47857566235 : Int) * (549755813888) - (172748454321) * (137438953472)) * (549755813888) = (18681810619) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (47857566235) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (172748454321) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18681810619) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37363621229) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (18681810619) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (37363621229)) * (103079215104000000000000) = (3502839490181386378771) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (37363621229) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3502839490181386378771) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (18681810619)) * (51539607552000000000000) = (1751419745512568189381) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18681810619) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1751419745512568189381) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3502839490181386378771) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1751419745512568189381) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-276414379955 : Int) * (549755813888) - (-161152520537) * (1099511627776)) * (1099511627776) = (45890661119) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-276414379955) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-161152520537) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (45890661119) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-17275898747 : Int) * (1099511627776) - (-322305041077) * (68719476736)) * (1099511627776) = (45890661125) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-17275898747) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-322305041077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (45890661125) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (45890661119) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (45890661125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (45890661119)) * (206158430208000000000000) = (6695866934204240605129) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (45890661119) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6695866934204240605129) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (45890661125)) * (1649267441664000000000) = (53566935480637563599) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (45890661125) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (53566935480637563599) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6695866934204240605129) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (53566935480637563599) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((482965376021 : Int) * (68719476736) - (-17275898747) * (1099511627776)) * (1099511627776) = (759379755973) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (482965376021) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-17275898747) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (759379755973) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((482965376033 : Int) * (1099511627776) - (-276414379955) * (1099511627776)) * (274877906944) = (189844938997) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (482965376033) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-276414379955) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (189844938997) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (759379755973) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (189844938997) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (759379755973)) * (329853488332800000000000) = (49517534571179477811313) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (759379755973) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (49517534571179477811313) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (189844938997)) * (82463372083200000000000) = (12379383643039398956257) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (189844938997) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (12379383643039398956257) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (49517534571179477811313) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (12379383643039398956257) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((842200161463 : Int) * (1099511627776) - (482965376033) * (549755813888)) * (1099511627776) = (1201434946893) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (842200161463) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (482965376033) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1201434946893) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1684400322973 : Int) * (1099511627776) - (482965376021) * (1099511627776)) * (137438953472) = (150179368369) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1684400322973) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (482965376021) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (150179368369) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1201434946893) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (150179368369) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1201434946893)) * (549755813888000000000000) = (2678213059690227673977) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1201434946893) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2678213059690227673977) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (150179368369)) * (68719476736000000000000) = (334776632477718651341) * (500000000000) * (137438953472) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (150179368369) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (334776632477718651341) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2678213059690227673977) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (334776632477718651341) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((3202129909567 : Int) * (1099511627776) - (1684400322973) * (1099511627776)) * (549755813888) = (758864793297) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3202129909567) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1684400322973) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (758864793297) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((1601064954789 : Int) * (549755813888) - (842200161463) * (549755813888)) * (274877906944) = (379432396663) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (1601064954789) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (842200161463) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (379432396663) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (758864793297) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (379432396663) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (758864793297)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (758864793297) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (379432396663)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (379432396663) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((15597727583 : Int) * (238721782050219331420160000000000000000000000000) - (101496912631765010400618495760967400701249087031) * (1099511627776)) * (238721782050219331420160000000000000000000000000) = (-98110393353129240779356736272384789617264712031) * (1099511627776) * (238721782050219331420160000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (15597727583) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (101496912631765010400618495760967400701249087031) (238721782050219331420160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-98110393353129240779356736272384789617264712031) (238721782050219331420160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (7460055689069354106880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (14920111378138708213760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((7798863797 : Int) * (7460055689069354106880000000000000000000000000) - (3171778519331128864465625154238848719861350457) * (549755813888)) * (14920111378138708213760000000000000000000000000) = (-6131899583598254742871319825076875753931685289) * (549755813888) * (7460055689069354106880000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (7798863797) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (3171778519331128864465625154238848719861350457) (7460055689069354106880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6131899583598254742871319825076875753931685289) (14920111378138708213760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-98110393353129240779356736272384789617264712031) (238721782050219331420160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6131899583598254742871319825076875753931685289) (14920111378138708213760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (824633720832000000000) + (-4148385563) * (1)) * (824633720832000000000) = (-4148385563) * (1) * (824633720832000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (17179869184000000000000) + (-86424699221) * (1)) * (17179869184000000000000) = (-86424699221) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)), (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-4148385563 : Int) * (1) + (0) * (824633720832000000000)) * (824633720832000000000) = (-4148385563) * (824633720832000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-86424699221 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (-86424699221) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)), (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (329853488332800000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-4148385563 : Int) * (329853488332800000000) + (-3239480466786606229) * (824633720832000000000)) * (549755813888000000000) = (-5399134114076600757) * (824633720832000000000) * (329853488332800000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-4148385563) (824633720832000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-3239480466786606229) (329853488332800000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5399134114076600757) (549755813888000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-86424699221 : Int) * (5497558138880000000000) + (-53991341094441643387) * (17179869184000000000000)) * (137438953472000000000000) = (-1349783528052438678443) * (17179869184000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-86424699221) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-53991341094441643387) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1349783528052438678443) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5399134114076600757) (549755813888000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1349783528052438678443) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-5399134114076600757 : Int) * (412316860416000000000000) + (-4190322018337235148739) * (549755813888000000000)) * (412316860416000000000000) = (-8239672603894685716489) * (549755813888000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-5399134114076600757) (549755813888000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4190322018337235148739) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-8239672603894685716489) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-1349783528052438678443 : Int) * (206158430208000000000000) + (-2095161007823513199931) * (137438953472000000000000)) * (412316860416000000000000) = (-8239672599804342435191) * (137438953472000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-1349783528052438678443) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2095161007823513199931) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-8239672599804342435191) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8239672603894685716489) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-8239672599804342435191) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-8239672603894685716489 : Int) * (8246337208320000000000) + (-21323030795870867189) * (412316860416000000000000)) * (412316860416000000000000) = (-9305824143688229075939) * (412316860416000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-8239672603894685716489) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-21323030795870867189) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9305824143688229075939) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-8239672599804342435191 : Int) * (2061584302080000000000) + (-5330757692446362001) * (412316860416000000000000)) * (412316860416000000000000) = (-9305824138293614835391) * (412316860416000000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-8239672599804342435191) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-5330757692446362001) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9305824138293614835391) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9305824143688229075939) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9305824138293614835391) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-9305824143688229075939 : Int) * (103079215104000000000000) + (872451943822538666039) * (412316860416000000000000)) * (137438953472000000000000) = (-1938672122799358137261) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-9305824143688229075939) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (872451943822538666039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1938672122799358137261) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-9305824138293614835391 : Int) * (17179869184000000000000) + (145408657477988297657) * (412316860416000000000000)) * (412316860416000000000000) = (-5816016358821895691623) * (412316860416000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-9305824138293614835391) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (145408657477988297657) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5816016358821895691623) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1938672122799358137261) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5816016358821895691623) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-1938672122799358137261 : Int) * (17179869184000000000000) + (384854421839644886167) * (137438953472000000000000)) * (5497558138880000000000) = (45606530076712038083) * (137438953472000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-1938672122799358137261) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (384854421839644886167) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (45606530076712038083) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-5816016358821895691623 : Int) * (51539607552000000000000) + (1154563266268934658493) * (412316860416000000000000)) * (412316860416000000000000) = (3420489771329581576321) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-5816016358821895691623) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1154563266268934658493) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3420489771329581576321) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (45606530076712038083) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (3420489771329581576321) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((45606530076712038083 : Int) * (103079215104000000000000) + (3502839490181386378771) * (5497558138880000000000)) * (412316860416000000000000) = (17431847716478948371309) * (5497558138880000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (45606530076712038083) (5497558138880000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3502839490181386378771) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17431847716478948371309) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((3420489771329581576321 : Int) * (51539607552000000000000) + (1751419745512568189381) * (412316860416000000000000)) * (412316860416000000000000) = (17431847735430127091369) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (3420489771329581576321) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1751419745512568189381) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17431847735430127091369) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17431847716478948371309) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17431847735430127091369) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (17431847716478948371309)) * (206158430208000000000000) = (17431847716478948371309) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17431847716478948371309) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17431847716478948371309) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (17431847735430127091369)) * (206158430208000000000000) = (17431847735430127091369) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17431847735430127091369) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17431847735430127091369) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17431847716478948371309) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17431847735430127091369) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (238721782050219331420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (22917291076821055816335360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-98110393353129240779356736272384789617264712031 : Int) * (206158430208000000000000) - (17431847735430127091369) * (238721782050219331420160000000000000000000000000)) * (22917291076821055816335360000000000000000000000000) = (-11356382834073380519656678133548680218346523683101) * (238721782050219331420160000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-98110393353129240779356736272384789617264712031) (238721782050219331420160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17431847735430127091369) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11356382834073380519656678133548680218346523683101) (22917291076821055816335360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (14920111378138708213760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (22917291076821055816335360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-6131899583598254742871319825076875753931685289 : Int) * (206158430208000000000000) - (17431847716478948371309) * (14920111378138708213760000000000000000000000000)) * (22917291076821055816335360000000000000000000000000) = (-11356382830473213479447164261206890575398687744529) * (14920111378138708213760000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-6131899583598254742871319825076875753931685289) (14920111378138708213760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17431847716478948371309) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11356382830473213479447164261206890575398687744529) (22917291076821055816335360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11356382834073380519656678133548680218346523683101) (22917291076821055816335360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11356382830473213479447164261206890575398687744529) (22917291076821055816335360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (6695866934204240605129) * (1)) * (206158430208000000000000) = (6695866934204240605129) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (6695866934204240605129) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6695866934204240605129) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (1649267441664000000000) + (53566935480637563599) * (1)) * (1649267441664000000000) = (53566935480637563599) * (1) * (1649267441664000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (53566935480637563599) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (53566935480637563599) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6695866934204240605129) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (53566935480637563599) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((6695866934204240605129 : Int) * (329853488332800000000000) + (49517534571179477811313) * (206158430208000000000000)) * (1649267441664000000000000) = (301154608329531313897597) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (6695866934204240605129) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (49517534571179477811313) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (301154608329531313897597) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((53566935480637563599 : Int) * (82463372083200000000000) + (12379383643039398956257) * (1649267441664000000000)) * (82463372083200000000000) = (15057730417071277136207) * (1649267441664000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (53566935480637563599) (1649267441664000000000)) + (Li2Lean.P0.Q11Data.N3.frac (12379383643039398956257) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15057730417071277136207) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (301154608329531313897597) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15057730417071277136207) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((301154608329531313897597 : Int) * (549755813888000000000000) + (2678213059690227673977) * (1649267441664000000000000)) * (206158430208000000000000) = (38648655938575249614941) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (301154608329531313897597) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2678213059690227673977) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (38648655938575249614941) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((15057730417071277136207 : Int) * (68719476736000000000000) + (334776632477718651341) * (82463372083200000000000)) * (412316860416000000000000) = (77297311880222697589081) * (82463372083200000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (15057730417071277136207) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (334776632477718651341) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (77297311880222697589081) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (38648655938575249614941) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (77297311880222697589081) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((38648655938575249614941 : Int) * (1) + (0) * (206158430208000000000000)) * (206158430208000000000000) = (38648655938575249614941) * (206158430208000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (38648655938575249614941) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (38648655938575249614941) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((77297311880222697589081 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (77297311880222697589081) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (77297311880222697589081) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (77297311880222697589081) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (38648655938575249614941) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (77297311880222697589081) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (22917291076821055816335360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (45834582153642111632670720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-11356382834073380519656678133548680218346523683101 : Int) * (412316860416000000000000) - (77297311880222697589081) * (22917291076821055816335360000000000000000000000000)) * (45834582153642111632670720000000000000000000000000) = (-31305404805084371960070828142326898549497002444327) * (22917291076821055816335360000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-11356382834073380519656678133548680218346523683101) (22917291076821055816335360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (77297311880222697589081) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-31305404805084371960070828142326898549497002444327) (45834582153642111632670720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (22917291076821055816335360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (3819548512803509302722560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-11356382830473213479447164261206890575398687744529 : Int) * (206158430208000000000000) - (38648655938575249614941) * (22917291076821055816335360000000000000000000000000)) * (3819548512803509302722560000000000000000000000000) = (-2608783733128543465074038760406424583112712605859) * (22917291076821055816335360000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-11356382830473213479447164261206890575398687744529) (22917291076821055816335360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (38648655938575249614941) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2608783733128543465074038760406424583112712605859) (3819548512803509302722560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31305404805084371960070828142326898549497002444327) (45834582153642111632670720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2608783733128543465074038760406424583112712605859) (3819548512803509302722560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (68719476736) - (-21179654055) * (51539607552000000000000)) * (51539607552000000000000) = (20346754111675458314171) * (51539607552000000000000) * (68719476736) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-21179654055) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (20346754111675458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-338874464963) * (103079215104000000000000)) * (103079215104000000000000) = (40693508231216719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-338874464963) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (40693508231216719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G031082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20346754111675458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40693508231216719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20346754111675458314171)) * (25769803776000000000000) = (20346754111675458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20346754111675458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20346754111675458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (40693508231216719454039)) * (51539607552000000000000) = (40693508231216719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (40693508231216719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (40693508231216719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G031082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20346754111675458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40693508231216719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (45834582153642111632670720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (15278194051214037210890240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-31305404805084371960070828142326898549497002444327 : Int) * (51539607552000000000000) - (40693508231216719454039) * (45834582153642111632670720000000000000000000000000)) * (15278194051214037210890240000000000000000000000000) = (-22498154909596764269409037018326042327928037273109) * (45834582153642111632670720000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-31305404805084371960070828142326898549497002444327) (45834582153642111632670720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (40693508231216719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-22498154909596764269409037018326042327928037273109) (15278194051214037210890240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3819548512803509302722560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (11458645538410527908167680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-2608783733128543465074038760406424583112712605859 : Int) * (25769803776000000000000) - (20346754111675458314171) * (3819548512803509302722560000000000000000000000000)) * (11458645538410527908167680000000000000000000000000) = (-16873616178563330382969543331131070805094973755077) * (3819548512803509302722560000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-2608783733128543465074038760406424583112712605859) (3819548512803509302722560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20346754111675458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16873616178563330382969543331131070805094973755077) (11458645538410527908167680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G031082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-22498154909596764269409037018326042327928037273109) (15278194051214037210890240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16873616178563330382969543331131070805094973755077) (11458645538410527908167680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G031082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-22498154909596764269409037018326042327928037273109) (15278194051214037210890240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16873616178563330382969543331131070805094973755077) (11458645538410527908167680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G031082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G031082FS48.v))) q11EdgeS005G031082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082E0.g q11EdgeS005G031082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G031082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F00.g q11EdgeS005G031082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P00.g q11EdgeS005G031082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P01.g q11EdgeS005G031082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P02.g q11EdgeS005G031082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P03.g q11EdgeS005G031082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P04.g q11EdgeS005G031082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P05.g q11EdgeS005G031082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P06.g q11EdgeS005G031082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082P07.g q11EdgeS005G031082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F01.g q11EdgeS005G031082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F02.g q11EdgeS005G031082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F03.g q11EdgeS005G031082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G031082F04.g q11EdgeS005G031082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G031082FS48.v))) = q11EdgeS005G031082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G031082DCore_exact : q11DIcore q11EdgeS005G031082Xp q11EdgeS005G031082Yp q11EdgeS005G031082PE q11EdgeS005G031082FE q11EdgeS005G031082E0 q11EdgeS005G031082E2 q11LiteralS005G031082FS48 = q11EdgeS005G031082D := by
  refine q11DICore082_exact q11EdgeS005G031082Xp q11EdgeS005G031082Yp q11EdgeS005G031082PE q11EdgeS005G031082FE q11EdgeS005G031082E0 q11EdgeS005G031082E2 q11LiteralS005G031082FS48 q11EdgeGlobals082L11 q11EdgeS005G031082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G031082Xp = N3.frac (-47173557577987500) (91065132923209889) := by simp only [q11EdgeS005G031082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G031082Yp = N3.frac (-19064852939415064581) (18213026584641977800) := by simp only [q11EdgeS005G031082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082FS48.c0 = N3.frac (4282937153562392928867601291453081749867195643035954626927420166985130774208299702492569648762416413943797575671600284317695987714565326198783305393708515500048032999065895125710655412352722433837307030843472816164933957554512390657104358899289153981215111651899133193118824426075941435368275802375947118662227737011732677389001473142933192429295592386518868955413012383060513873934212450551348354164673716560420527062008800565555481920750680536744328407279336563659480334857651356083103154203361570111022957312012274465187106802320137330141578785289457733760666904306109272123520002120271264952483363103209859443545037649050983056460783661094248528082239883575260123564878856868749067802323508876968674840318175777670513334715019113700873282723009973080695373699849198882845901003142705027683264418737837079150081) (11191854118379571291764907480446351499967754617855866575230385378757555086947899309123041096039459426648661509112779660555387875670675033057106219820052135413968871132912116553928302281456926132644856317779928765615512548818487722995348715233774898365559076575989526314503530218103664931511029770431745156765328123842811125594571102553668131261569819341845362123930822076322915285100463200444063821864113844439470761803320362819340542829384955793664138537595263634088321891809644921344430379347725873755347847299092465291415537490668463451567001481423540146737878052999651741143967035903702916602373277375027548626391494996130991047634116140655300486801004851407577242505377223023531870031419964425055572203829837182032911563067273947266422441196399656348195569546097711911916153338085424070538386418737837079150081) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082FS48.c1 = N3.frac (25012117330832810697212703021419647768477276013543992165061821327295830646156126298944229860499495384897807364716393625660594413588913534427344924017276942782903813819410007511796058550243833755278794718060461394313499539616297555967094059482745220378030443181974646463498035013223940549729689228736616058795236359736334342956831808590903849812053338056431153510947081684940016429612316868871500834698148784198995436116717262057041702241473664449253896095716216097345304122465154554506507347569434019742694959823051419216910431214750749143155291074634488095749935375428479856776228215953400842417248505180422773398760517237887079765418519956676013138952863772015015505270039077307154164374919035296444780856878698524387994332328909213607280328505268724100712851057661771573276464669232258609154984347731783355516093794577505648991) (1019187682947409684121378684812501267381107408758868290977694973844680984940167317440554011610917507513432354846988916501973389111946929464319439269656427819634881803352802006453965336303986593805848882899920237549930473637616385407773998033192756885212154533244670753109528147752982259435453177413786966327182226874664118664838108645564372048707754130412603905738670492847838847823319463123583115685028924998992186342086996101619970675592704076880420516130975887986998399288551303569212466923916031879187983732310398093352279070862763412089495275671758545097846295153236391166649790108397985625496698342882787761264154714813002754965766748598391580157686114207273061345399067336746756821301205327472641659316798661649564479547724705374132279163738087994140221439386345331101265874019079470820379298969040302889362664017922494351009) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G031082FS48.s0 = N3.frac (-10339924948747192837392040729461224601755443137732379220092231042789730590156724391880626779753030193822250581224849491138342658818541612174495772311613271454995110978103358454524792731604542683099176742342653423089587865432321924505157349682808607283914984036100989413292520104915557160891405482652524198249312660259224938278452733721267515296273060038520617997064003036762261322718567172034945000916056975289291564573182917923758373313498828809294161200483583265610160704635306616005576834885663275648747197380529176525758950118627709526119221950536129781561307348768831069798598168375494774905267302350016054137870596407238896090027491164298308068108701994150973578030564680961500172437497138193153647799007795616229527283494167067795897384607653965954873921518250329987124323240994587859289469648629542000000000) (11191854118379571291764907480446351499967754617855866575230385378757555086947899309123041096039459426648661509112779660555387875670675033057106219820052135413968871132912116553928302281456926132644856317779928765615512548818487722995348715233774898365559076575989526314503530218103664931511029770431745156765328123842811125594571102553668131261569819341845362123930822076322915285100463200444063821864113844439470761803320362819340542829384955793664138537595263634088321891809644921344430379347725873755347847299092465291415537490668463451567001481423540146737878052999651741143967035903702916602373277375027548626391494996130991047634116140655300486801004851407577242505377223023531870031419964425055572203829837182032911563067273947266422441196399656348195569546097711911916153338085424070538386418737837079150081) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G031082FS48.s1 = N3.frac (1018880722684622362062059020746948273006592448468883869731441895646523799547766327036371070585336345111875503485112498761533104258779662960040529698393867496058898303226318383050336002457493622400715047188533854405306010531382958131999971473452441296980648087162581724872510504682279232912173135215510670543838948233405554069453207207513214756507996045020276403431177222152403877647342156492388004244904505398919418309706499353974588170132914466549201954630129294903543026280803346767322033254406234166487327847298809662236975003250011425468569235407200312507577631036531788145986075415919293026258089891319145834356596484903271855672064816161767742989785363109932959116606834219568273236535259662449714012951685186433623584622171053267899372951887860432507792231059454545626441315181655607106841140488598144903123565106272125000000) (1019187682947409684121378684812501267381107408758868290977694973844680984940167317440554011610917507513432354846988916501973389111946929464319439269656427819634881803352802006453965336303986593805848882899920237549930473637616385407773998033192756885212154533244670753109528147752982259435453177413786966327182226874664118664838108645564372048707754130412603905738670492847838847823319463123583115685028924998992186342086996101619970675592704076880420516130975887986998399288551303569212466923916031879187983732310398093352279070862763412089495275671758545097846295153236391166649790108397985625496698342882787761264154714813002754965766748598391580157686114207273061345399067336746756821301205327472641659316798661649564479547724705374132279163738087994140221439386345331101265874019079470820379298969040302889362664017922494351009) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G031082FS48.v.lo = N3.frac (-338874464963) (1099511627776) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G031082FS48.v.hi = N3.frac (-21179654055) (68719476736) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G031082FS48.d.lo = N3.frac (64032157213) (1099511627776) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G031082FS48.d.hi = N3.frac (32016079037) (549755813888) := by simp only [q11LiteralS005G031082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G031082P00.g.lo = N3.frac (226498880839) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G031082P00.g.hi = N3.frac (226498880841) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G031082P00.l.lo = N3.frac (-1324854982447) (2199023255552) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G031082P00.l.hi = N3.frac (-1324854982445) (2199023255552) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G031082P00.a.lo = N3.frac (-615095085049) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G031082P00.a.hi = N3.frac (-615095085047) (1099511627776) := by simp only [q11EdgeS005G031082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G031082PE.getD 0 dflt).g.lo = q11EdgeS005G031082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G031082PE.getD 0 dflt).g.lo = N3.frac (226498880839) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G031082PE.getD 0 dflt).g.hi = q11EdgeS005G031082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G031082PE.getD 0 dflt).g.hi = N3.frac (226498880841) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G031082PE.getD 0 dflt).l.lo = q11EdgeS005G031082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G031082PE.getD 0 dflt).l.lo = N3.frac (-1324854982447) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G031082PE.getD 0 dflt).l.hi = q11EdgeS005G031082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G031082PE.getD 0 dflt).l.hi = N3.frac (-1324854982445) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G031082PE.getD 0 dflt).a.lo = q11EdgeS005G031082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G031082PE.getD 0 dflt).a.lo = N3.frac (-615095085049) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G031082PE.getD 0 dflt).a.hi = q11EdgeS005G031082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G031082PE.getD 0 dflt).a.hi = N3.frac (-615095085047) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-47173557577987500 : Int) * 1 < (0 : Int) * 91065132923209889 := by decide +kernel
  have hBridge38 : q11EdgeS005G031082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-47173557577987500 : Int) * (-1324854982445 : Int) * (50063586267018157132645138432 : Int) = (15624530699213206507732359375 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) = N3.frac (15624530699213206507732359375) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-47173557577987500 : Int) * (-1324854982447 : Int) * (50063586267018157132645138432 : Int) = (15624530699236793286521353125 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) = N3.frac (15624530699236793286521353125) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (18213026584641977800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-19064852939415064581 : Int) * 1 < (0 : Int) * 18213026584641977800 := by decide +kernel
  have hBridge52 : q11EdgeS005G031082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-19064852939415064581 : Int) * (-615095085047 : Int) * (20025434506807262853058055372800 : Int) = (11726697340178057086883192420307 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi) = N3.frac (11726697340178057086883192420307) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-19064852939415064581 : Int) * (-615095085049 : Int) * (20025434506807262853058055372800 : Int) = (11726697340216186792762022549469 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo) = N3.frac (11726697340216186792762022549469) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((15624530699213206507732359375 : Int) * 20025434506807262853058055372800 + (11726697340178057086883192420307 : Int) * 50063586267018157132645138432) * (20025434506807262853058055372800 : Int) = (17976509619863339689976136170307 : Int) * 50063586267018157132645138432 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) = N3.frac (17976509619863339689976136170307) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((15624530699236793286521353125 : Int) * 20025434506807262853058055372800 + (11726697340216186792762022549469 : Int) * 50063586267018157132645138432) * (20025434506807262853058055372800 : Int) = (17976509619910904107370563799469 : Int) * 50063586267018157132645138432 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) = N3.frac (17976509619910904107370563799469) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G031082P01.g.lo = N3.frac (300577194459) (1099511627776) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G031082P01.g.hi = N3.frac (9393037327) (34359738368) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G031082P01.l.lo = N3.frac (-32533092085) (68719476736) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G031082P01.l.hi = N3.frac (-260264736677) (549755813888) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G031082P01.a.lo = N3.frac (-803026837651) (1099511627776) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G031082P01.a.hi = N3.frac (-803026837649) (1099511627776) := by simp only [q11EdgeS005G031082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G031082PE.getD 1 dflt).g.lo = q11EdgeS005G031082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G031082PE.getD 1 dflt).g.lo = N3.frac (300577194459) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G031082PE.getD 1 dflt).g.hi = q11EdgeS005G031082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G031082PE.getD 1 dflt).g.hi = N3.frac (9393037327) (34359738368) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G031082PE.getD 1 dflt).l.lo = q11EdgeS005G031082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G031082PE.getD 1 dflt).l.lo = N3.frac (-32533092085) (68719476736) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G031082PE.getD 1 dflt).l.hi = q11EdgeS005G031082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G031082PE.getD 1 dflt).l.hi = N3.frac (-260264736677) (549755813888) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G031082PE.getD 1 dflt).a.lo = q11EdgeS005G031082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G031082PE.getD 1 dflt).a.lo = N3.frac (-803026837651) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G031082PE.getD 1 dflt).a.hi = q11EdgeS005G031082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G031082PE.getD 1 dflt).a.hi = N3.frac (-803026837649) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-47173557577987500 : Int) * (-260264736677 : Int) * (12515896566754539283161284608 : Int) = (3069403385288053644774384375 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge95 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) = N3.frac (3069403385288053644774384375) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-47173557577987500 : Int) * (-32533092085 : Int) * (1564487070844317410395160576 : Int) = (383675423165429226619734375 : Int) * 91065132923209889 * 68719476736 := by decide +kernel
  have hBridge100 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) = N3.frac (383675423165429226619734375) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-19064852939415064581 : Int) * (-803026837649 : Int) * (20025434506807262853058055372800 : Int) = (15309588566181721498311537210069 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi) = N3.frac (15309588566181721498311537210069) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-19064852939415064581 : Int) * (-803026837651 : Int) * (20025434506807262853058055372800 : Int) = (15309588566219851204190367339231 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo) = N3.frac (15309588566219851204190367339231) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((3069403385288053644774384375 : Int) * 20025434506807262853058055372800 + (15309588566181721498311537210069 : Int) * 12515896566754539283161284608) * (20025434506807262853058055372800 : Int) = (20220633982642607329950552210069 : Int) * 12515896566754539283161284608 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) = N3.frac (20220633982642607329950552210069) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((383675423165429226619734375 : Int) * 20025434506807262853058055372800 + (15309588566219851204190367339231 : Int) * 1564487070844317410395160576) * (20025434506807262853058055372800 : Int) = (20220633982737345304922967339231 : Int) * 1564487070844317410395160576 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) = N3.frac (20220633982737345304922967339231) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G031082P02.g.lo = N3.frac (356406911135) (1099511627776) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G031082P02.g.hi = N3.frac (356406911137) (1099511627776) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G031082P02.l.lo = N3.frac (-372904135611) (1099511627776) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G031082P02.l.hi = N3.frac (-186452067805) (549755813888) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G031082P02.a.lo = N3.frac (-473580950941) (549755813888) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G031082P02.a.hi = N3.frac (-118395237735) (137438953472) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G031082PE.getD 2 dflt).g.lo = q11EdgeS005G031082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G031082PE.getD 2 dflt).g.lo = N3.frac (356406911135) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G031082PE.getD 2 dflt).g.hi = q11EdgeS005G031082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G031082PE.getD 2 dflt).g.hi = N3.frac (356406911137) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G031082PE.getD 2 dflt).l.lo = q11EdgeS005G031082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G031082PE.getD 2 dflt).l.lo = N3.frac (-372904135611) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G031082PE.getD 2 dflt).l.hi = q11EdgeS005G031082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G031082PE.getD 2 dflt).l.hi = N3.frac (-186452067805) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G031082PE.getD 2 dflt).a.lo = q11EdgeS005G031082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G031082PE.getD 2 dflt).a.lo = N3.frac (-473580950941) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G031082PE.getD 2 dflt).a.hi = q11EdgeS005G031082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G031082PE.getD 2 dflt).a.hi = N3.frac (-118395237735) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-47173557577987500 : Int) * (-186452067805 : Int) * (12515896566754539283161284608 : Int) = (2198901839033499231360609375 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) = N3.frac (2198901839033499231360609375) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-47173557577987500 : Int) * (-372904135611 : Int) * (25031793133509078566322569216 : Int) = (4397803678078791852115715625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) = N3.frac (4397803678078791852115715625) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (500635862670181571326451384320 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-19064852939415064581 : Int) * (-118395237735 : Int) * (500635862670181571326451384320 : Int) = (451437559228972024581574632807 : Int) * 18213026584641977800 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi) = N3.frac (451437559228972024581574632807) (500635862670181571326451384320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-19064852939415064581 : Int) * (-473580950941 : Int) * (10012717253403631426529027686400 : Int) = (9028751184598505344570907720721 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo) = N3.frac (9028751184598505344570907720721) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (500635862670181571326451384320 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (500635862670181571326451384320 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((2198901839033499231360609375 : Int) * 500635862670181571326451384320 + (451437559228972024581574632807 : Int) * 12515896566754539283161284608) * (500635862670181571326451384320 : Int) = (539393632790311993835999007807 : Int) * 12515896566754539283161284608 * 500635862670181571326451384320 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) = N3.frac (539393632790311993835999007807) (500635862670181571326451384320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((4397803678078791852115715625 : Int) * 10012717253403631426529027686400 + (9028751184598505344570907720721 : Int) * 25031793133509078566322569216) * (10012717253403631426529027686400 : Int) = (10787872655830022085417193970721 : Int) * 25031793133509078566322569216 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) = N3.frac (10787872655830022085417193970721) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G031082P03.g.lo = N3.frac (197002205387) (549755813888) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G031082P03.g.hi = N3.frac (394004410785) (1099511627776) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G031082P03.l.lo = N3.frac (-459811441715) (2199023255552) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G031082P03.l.hi = N3.frac (-57476430211) (274877906944) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G031082P03.a.lo = N3.frac (-1057687704327) (1099511627776) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G031082P03.a.hi = N3.frac (-1057687704325) (1099511627776) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G031082PE.getD 3 dflt).g.lo = q11EdgeS005G031082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G031082PE.getD 3 dflt).g.lo = N3.frac (197002205387) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G031082PE.getD 3 dflt).g.hi = q11EdgeS005G031082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G031082PE.getD 3 dflt).g.hi = N3.frac (394004410785) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G031082PE.getD 3 dflt).l.lo = q11EdgeS005G031082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G031082PE.getD 3 dflt).l.lo = N3.frac (-459811441715) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G031082PE.getD 3 dflt).l.hi = q11EdgeS005G031082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G031082PE.getD 3 dflt).l.hi = N3.frac (-57476430211) (274877906944) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G031082PE.getD 3 dflt).a.lo = q11EdgeS005G031082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G031082PE.getD 3 dflt).a.lo = N3.frac (-1057687704327) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G031082PE.getD 3 dflt).a.hi = q11EdgeS005G031082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G031082PE.getD 3 dflt).a.hi = N3.frac (-1057687704325) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-47173557577987500 : Int) * (-57476430211 : Int) * (6257948283377269641580642304 : Int) = (677841922483947183395090625 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge191 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) = N3.frac (677841922483947183395090625) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-47173557577987500 : Int) * (-459811441715 : Int) * (50063586267018157132645138432 : Int) = (5422735380189998980812140625 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) = N3.frac (5422735380189998980812140625) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-19064852939415064581 : Int) * (-1057687704325 : Int) * (801017380272290514122322214912 : Int) = (806586421551345918599980320513 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi) = N3.frac (806586421551345918599980320513) (801017380272290514122322214912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-19064852939415064581 : Int) * (-1057687704327 : Int) * (20025434506807262853058055372800 : Int) = (20164660538821777670878338141987 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo) = N3.frac (20164660538821777670878338141987) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((677841922483947183395090625 : Int) * 801017380272290514122322214912 + (806586421551345918599980320513 : Int) * 6257948283377269641580642304) * (801017380272290514122322214912 : Int) = (893350187629291158074551920513 : Int) * 6257948283377269641580642304 * 801017380272290514122322214912 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) = N3.frac (893350187629291158074551920513) (801017380272290514122322214912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((5422735380189998980812140625 : Int) * 20025434506807262853058055372800 + (20164660538821777670878338141987 : Int) * 50063586267018157132645138432) * (20025434506807262853058055372800 : Int) = (22333754690897777263203194391987 : Int) * 50063586267018157132645138432 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) = N3.frac (22333754690897777263203194391987) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G031082P04.g.lo = N3.frac (414253466263) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G031082P04.g.hi = N3.frac (414253466265) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G031082P04.l.lo = N3.frac (-47846800015) (549755813888) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G031082P04.l.hi = N3.frac (-95693600029) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G031082P04.a.lo = N3.frac (-1143525445725) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G031082P04.a.hi = N3.frac (-1143525445723) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G031082PE.getD 4 dflt).g.lo = q11EdgeS005G031082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G031082PE.getD 4 dflt).g.lo = N3.frac (414253466263) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G031082PE.getD 4 dflt).g.hi = q11EdgeS005G031082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G031082PE.getD 4 dflt).g.hi = N3.frac (414253466265) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G031082PE.getD 4 dflt).l.lo = q11EdgeS005G031082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G031082PE.getD 4 dflt).l.lo = N3.frac (-47846800015) (549755813888) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G031082PE.getD 4 dflt).l.hi = q11EdgeS005G031082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G031082PE.getD 4 dflt).l.hi = N3.frac (-95693600029) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G031082PE.getD 4 dflt).a.lo = q11EdgeS005G031082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G031082PE.getD 4 dflt).a.lo = N3.frac (-1143525445725) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G031082PE.getD 4 dflt).a.hi = q11EdgeS005G031082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G031082PE.getD 4 dflt).a.hi = N3.frac (-1143525445723) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-47173557577987500 : Int) * (-95693600029 : Int) * (25031793133509078566322569216 : Int) = (1128551887703234449940409375 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) = N3.frac (1128551887703234449940409375) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-47173557577987500 : Int) * (-47846800015 : Int) * (12515896566754539283161284608 : Int) = (564275943857513919667453125 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge244 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) = N3.frac (564275943857513919667453125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-19064852939415064581 : Int) * (-1143525445723 : Int) * (20025434506807262853058055372800 : Int) = (21801144455188058439888855237063 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi) = N3.frac (21801144455188058439888855237063) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-19064852939415064581 : Int) * (-1143525445725 : Int) * (801017380272290514122322214912 : Int) = (872045778209047525830707414649 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo) = N3.frac (872045778209047525830707414649) (801017380272290514122322214912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((1128551887703234449940409375 : Int) * 20025434506807262853058055372800 + (21801144455188058439888855237063 : Int) * 25031793133509078566322569216) * (20025434506807262853058055372800 : Int) = (22703985965350645999841182737063 : Int) * 25031793133509078566322569216 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) = N3.frac (22703985965350645999841182737063) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((564275943857513919667453125 : Int) * 801017380272290514122322214912 + (872045778209047525830707414649 : Int) * 12515896566754539283161284608) * (801017380272290514122322214912 : Int) = (908159438615928416689424414649 : Int) * 12515896566754539283161284608 * 801017380272290514122322214912 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) = N3.frac (908159438615928416689424414649) (801017380272290514122322214912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G031082P05.g.lo = N3.frac (418340621357) (1099511627776) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G031082P05.g.hi = N3.frac (26146288835) (68719476736) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G031082P05.l.lo = N3.frac (28652316045) (1099511627776) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G031082P05.l.hi = N3.frac (14326158023) (549755813888) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G031082P05.a.lo = N3.frac (-605674850935) (549755813888) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G031082P05.a.hi = N3.frac (-302837425467) (274877906944) := by simp only [q11EdgeS005G031082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G031082PE.getD 5 dflt).g.lo = q11EdgeS005G031082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G031082PE.getD 5 dflt).g.lo = N3.frac (418340621357) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G031082PE.getD 5 dflt).g.hi = q11EdgeS005G031082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G031082PE.getD 5 dflt).g.hi = N3.frac (26146288835) (68719476736) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G031082PE.getD 5 dflt).l.lo = q11EdgeS005G031082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G031082PE.getD 5 dflt).l.lo = N3.frac (28652316045) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G031082PE.getD 5 dflt).l.hi = q11EdgeS005G031082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G031082PE.getD 5 dflt).l.hi = N3.frac (14326158023) (549755813888) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G031082PE.getD 5 dflt).a.lo = q11EdgeS005G031082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G031082PE.getD 5 dflt).a.lo = N3.frac (-605674850935) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G031082PE.getD 5 dflt).a.hi = q11EdgeS005G031082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G031082PE.getD 5 dflt).a.hi = N3.frac (-302837425467) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-47173557577987500 : Int) * (14326158023 : Int) * (12515896566754539283161284608 : Int) = (-168953960092334517829678125 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge287 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) = N3.frac (-168953960092334517829678125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-47173557577987500 : Int) * (28652316045 : Int) * (25031793133509078566322569216 : Int) = (-337907920172875646264859375 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) = N3.frac (-337907920172875646264859375) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-19064852939415064581 : Int) * (-302837425467 : Int) * (5006358626701815713264513843200 : Int) = (5773550981079425486625579084327 : Int) * 18213026584641977800 * 274877906944 := by decide +kernel
  have hBridge297 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi) = N3.frac (5773550981079425486625579084327) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-19064852939415064581 : Int) * (-605674850935 : Int) * (2002543450680726285305805537280 : Int) = (2309420392435583165238114646647 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge302 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo) = N3.frac (2309420392435583165238114646647) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-168953960092334517829678125 : Int) * 5006358626701815713264513843200 + (5773550981079425486625579084327 : Int) * 12515896566754539283161284608) * (5006358626701815713264513843200 : Int) = (5705969397042491679493707834327 : Int) * 12515896566754539283161284608 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) = N3.frac (5705969397042491679493707834327) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-337907920172875646264859375 : Int) * 2002543450680726285305805537280 + (2309420392435583165238114646647 : Int) * 25031793133509078566322569216) * (2002543450680726285305805537280 : Int) = (2282387758821753113536925896647 : Int) * 25031793133509078566322569216 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) = N3.frac (2282387758821753113536925896647) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G031082P06.g.lo = N3.frac (203745606439) (549755813888) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G031082P06.g.hi = N3.frac (50936401611) (137438953472) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G031082P06.l.lo = N3.frac (143393621499) (1099511627776) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G031082P06.l.hi = N3.frac (286787243013) (2199023255552) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G031082P06.a.lo = N3.frac (-1265906779005) (1099511627776) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G031082P06.a.hi = N3.frac (-1265906779003) (1099511627776) := by simp only [q11EdgeS005G031082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G031082PE.getD 6 dflt).g.lo = q11EdgeS005G031082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G031082PE.getD 6 dflt).g.lo = N3.frac (203745606439) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G031082PE.getD 6 dflt).g.hi = q11EdgeS005G031082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G031082PE.getD 6 dflt).g.hi = N3.frac (50936401611) (137438953472) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G031082PE.getD 6 dflt).l.lo = q11EdgeS005G031082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G031082PE.getD 6 dflt).l.lo = N3.frac (143393621499) (1099511627776) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G031082PE.getD 6 dflt).l.hi = q11EdgeS005G031082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G031082PE.getD 6 dflt).l.hi = N3.frac (286787243013) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G031082PE.getD 6 dflt).a.lo = q11EdgeS005G031082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G031082PE.getD 6 dflt).a.lo = N3.frac (-1265906779005) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G031082PE.getD 6 dflt).a.hi = q11EdgeS005G031082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G031082PE.getD 6 dflt).a.hi = N3.frac (-1265906779003) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-47173557577987500 : Int) * (286787243013 : Int) * (50063586267018157132645138432 : Int) = (-3382193630226512215494084375 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) = N3.frac (-3382193630226512215494084375) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-47173557577987500 : Int) * (143393621499 : Int) * (25031793133509078566322569216 : Int) = (-1691096815024805687288315625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge340 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) = N3.frac (-1691096815024805687288315625) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-19064852939415064581 : Int) * (-1265906779003 : Int) * (20025434506807262853058055372800 : Int) = (24134326576700801106628939792743 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi) = N3.frac (24134326576700801106628939792743) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-19064852939415064581 : Int) * (-1265906779005 : Int) * (4005086901361452570611611074560 : Int) = (4826865315347786162501553984381 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo) = N3.frac (4826865315347786162501553984381) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-3382193630226512215494084375 : Int) * 20025434506807262853058055372800 + (24134326576700801106628939792743 : Int) * 50063586267018157132645138432) * (20025434506807262853058055372800 : Int) = (22781449124610196220431306042743 : Int) * 50063586267018157132645138432 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) = N3.frac (22781449124610196220431306042743) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1691096815024805687288315625 : Int) * 4005086901361452570611611074560 + (4826865315347786162501553984381 : Int) * 25031793133509078566322569216) * (4005086901361452570611611074560 : Int) = (4556289824943817252535423484381 : Int) * 25031793133509078566322569216 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) = N3.frac (4556289824943817252535423484381) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G031082P07.g.lo = N3.frac (191430264937) (549755813888) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G031082P07.g.hi = N3.frac (47857566235) (137438953472) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G031082P07.l.lo = N3.frac (124649549059) (549755813888) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G031082P07.l.hi = N3.frac (498598196243) (2199023255552) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G031082P07.a.lo = N3.frac (-327634510893) (274877906944) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G031082P07.a.hi = N3.frac (-655269021785) (549755813888) := by simp only [q11EdgeS005G031082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G031082PE.getD 7 dflt).g.lo = q11EdgeS005G031082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G031082PE.getD 7 dflt).g.lo = N3.frac (191430264937) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G031082PE.getD 7 dflt).g.hi = q11EdgeS005G031082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G031082PE.getD 7 dflt).g.hi = N3.frac (47857566235) (137438953472) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G031082PE.getD 7 dflt).l.lo = q11EdgeS005G031082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G031082PE.getD 7 dflt).l.lo = N3.frac (124649549059) (549755813888) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G031082PE.getD 7 dflt).l.hi = q11EdgeS005G031082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G031082PE.getD 7 dflt).l.hi = N3.frac (498598196243) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G031082PE.getD 7 dflt).a.lo = q11EdgeS005G031082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G031082PE.getD 7 dflt).a.lo = N3.frac (-327634510893) (274877906944) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G031082PE.getD 7 dflt).a.hi = q11EdgeS005G031082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G031082PE.getD 7 dflt).a.hi = N3.frac (-655269021785) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-47173557577987500 : Int) * (498598196243 : Int) * (50063586267018157132645138432 : Int) = (-5880162679687467825500240625 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) = N3.frac (-5880162679687467825500240625) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-47173557577987500 : Int) * (124649549059 : Int) * (12515896566754539283161284608 : Int) = (-1470040669901228524934690625 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge388 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) = N3.frac (-1470040669901228524934690625) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-19064852939415064581 : Int) * (-655269021785 : Int) * (2002543450680726285305805537280 : Int) = (2498521507217078247616894179417 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi) = N3.frac (2498521507217078247616894179417) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-19064852939415064581 : Int) * (-327634510893 : Int) * (5006358626701815713264513843200 : Int) = (6246303768052228045511942980833 : Int) * 18213026584641977800 * 274877906944 := by decide +kernel
  have hBridge398 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo) = N3.frac (6246303768052228045511942980833) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-5880162679687467825500240625 : Int) * 2002543450680726285305805537280 + (2498521507217078247616894179417 : Int) * 50063586267018157132645138432) * (2002543450680726285305805537280 : Int) = (2263315000029579534596884554417 : Int) * 50063586267018157132645138432 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) = N3.frac (2263315000029579534596884554417) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-1470040669901228524934690625 : Int) * 5006358626701815713264513843200 + (6246303768052228045511942980833 : Int) * 12515896566754539283161284608) * (5006358626701815713264513843200 : Int) = (5658287500091736635538066730833 : Int) * 12515896566754539283161284608 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) = N3.frac (5658287500091736635538066730833) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G031082P08.g.lo = N3.frac (172748454321) (549755813888) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G031082P08.g.hi = N3.frac (345496908645) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G031082P08.l.lo = N3.frac (86818055851) (274877906944) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G031082P08.l.hi = N3.frac (347272223405) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G031082P08.a.lo = N3.frac (-1347612305227) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G031082P08.a.hi = N3.frac (-1347612305225) (1099511627776) := by simp only [q11EdgeS005G031082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G031082PE.getD 8 dflt).g.lo = q11EdgeS005G031082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G031082PE.getD 8 dflt).g.lo = N3.frac (172748454321) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G031082PE.getD 8 dflt).g.hi = q11EdgeS005G031082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G031082PE.getD 8 dflt).g.hi = N3.frac (345496908645) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G031082PE.getD 8 dflt).l.lo = q11EdgeS005G031082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G031082PE.getD 8 dflt).l.lo = N3.frac (86818055851) (274877906944) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G031082PE.getD 8 dflt).l.hi = q11EdgeS005G031082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G031082PE.getD 8 dflt).l.hi = N3.frac (347272223405) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G031082PE.getD 8 dflt).a.lo = q11EdgeS005G031082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G031082PE.getD 8 dflt).a.lo = N3.frac (-1347612305227) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G031082PE.getD 8 dflt).a.hi = q11EdgeS005G031082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G031082PE.getD 8 dflt).a.hi = N3.frac (-1347612305225) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-47173557577987500 : Int) * (347272223405 : Int) * (25031793133509078566322569216 : Int) = (-4095516556507876452574359375 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) = N3.frac (-4095516556507876452574359375) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-47173557577987500 : Int) * (86818055851 : Int) * (6257948283377269641580642304 : Int) = (-1023879139124020765794965625 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge436 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) = N3.frac (-1023879139124020765794965625) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-19064852939415064581 : Int) * (-1347612305225 : Int) * (801017380272290514122322214912 : Int) = (1027681216738430097723746349429 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi) = N3.frac (1027681216738430097723746349429) (801017380272290514122322214912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-19064852939415064581 : Int) * (-1347612305227 : Int) * (20025434506807262853058055372800 : Int) = (25692030418498882148972488864887 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo) = N3.frac (25692030418498882148972488864887) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-4095516556507876452574359375 : Int) * 801017380272290514122322214912 + (1027681216738430097723746349429 : Int) * 25031793133509078566322569216) * (801017380272290514122322214912 : Int) = (896624686930178051241366849429 : Int) * 25031793133509078566322569216 * 801017380272290514122322214912 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi)) = N3.frac (896624686930178051241366849429) (801017380272290514122322214912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-1023879139124020765794965625 : Int) * 20025434506807262853058055372800 + (25692030418498882148972488864887 : Int) * 6257948283377269641580642304) * (20025434506807262853058055372800 : Int) = (22415617173302015698428598864887 : Int) * 6257948283377269641580642304 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo)) = N3.frac (22415617173302015698428598864887) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G031082F00.g.lo = N3.frac (-322305041077) (1099511627776) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G031082F00.g.hi = N3.frac (-161152520537) (549755813888) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G031082F00.l.lo = N3.frac (-937183625159) (2199023255552) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G031082F00.l.hi = N3.frac (-937183625157) (2199023255552) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G031082F00.a.lo = N3.frac (858154172761) (1099511627776) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G031082F00.a.hi = N3.frac (214538543191) (274877906944) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G031082FE.getD 0 dflt).g.lo = q11EdgeS005G031082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G031082FE.getD 0 dflt).g.lo = N3.frac (-322305041077) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G031082FE.getD 0 dflt).g.hi = q11EdgeS005G031082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G031082FE.getD 0 dflt).g.hi = N3.frac (-161152520537) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G031082FE.getD 0 dflt).l.lo = q11EdgeS005G031082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G031082FE.getD 0 dflt).l.lo = N3.frac (-937183625159) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G031082FE.getD 0 dflt).l.hi = q11EdgeS005G031082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G031082FE.getD 0 dflt).l.hi = N3.frac (-937183625157) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G031082FE.getD 0 dflt).a.lo = q11EdgeS005G031082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G031082FE.getD 0 dflt).a.lo = N3.frac (858154172761) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G031082FE.getD 0 dflt).a.hi = q11EdgeS005G031082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G031082FE.getD 0 dflt).a.hi = N3.frac (214538543191) (274877906944) := hBridge473.trans hBridge462
  have hInt475 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-47173557577987500 : Int) * (-937183625157 : Int) * (50063586267018157132645138432 : Int) = (11052571425622698498607884375 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) = N3.frac (11052571425622698498607884375) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-47173557577987500 : Int) * (-937183625159 : Int) * (50063586267018157132645138432 : Int) = (11052571425646285277396878125 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) = N3.frac (11052571425646285277396878125) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-19064852939415064581 : Int) * (214538543191 : Int) * (5006358626701815713264513843200 : Int) = (-4090145775772762138886922817971 : Int) * 18213026584641977800 * 274877906944 := by decide +kernel
  have hBridge489 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi) = N3.frac (-4090145775772762138886922817971) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-19064852939415064581 : Int) * (858154172761 : Int) * (20025434506807262853058055372800 : Int) = (-16360583103033853996729446078141 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo) = N3.frac (-16360583103033853996729446078141) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((11052571425622698498607884375 : Int) * 5006358626701815713264513843200 + (-4090145775772762138886922817971 : Int) * 50063586267018157132645138432) * (5006358626701815713264513843200 : Int) = (-2984888633210492289026134380471 : Int) * 50063586267018157132645138432 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) = N3.frac (-2984888633210492289026134380471) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((11052571425646285277396878125 : Int) * 20025434506807262853058055372800 + (-16360583103033853996729446078141 : Int) * 50063586267018157132645138432) * (20025434506807262853058055372800 : Int) = (-11939554532775339885770694828141 : Int) * 50063586267018157132645138432 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) = N3.frac (-11939554532775339885770694828141) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G031082F01.g.lo = N3.frac (-276414379955) (1099511627776) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G031082F01.g.hi = N3.frac (-17275898747) (68719476736) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G031082F01.l.lo = N3.frac (937255826449) (2199023255552) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G031082F01.l.hi = N3.frac (468627913225) (1099511627776) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G031082F01.a.lo = N3.frac (347164294829) (274877906944) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G031082F01.a.hi = N3.frac (694328589659) (549755813888) := by simp only [q11EdgeS005G031082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G031082FE.getD 1 dflt).g.lo = q11EdgeS005G031082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G031082FE.getD 1 dflt).g.lo = N3.frac (-276414379955) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G031082FE.getD 1 dflt).g.hi = q11EdgeS005G031082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G031082FE.getD 1 dflt).g.hi = N3.frac (-17275898747) (68719476736) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G031082FE.getD 1 dflt).l.lo = q11EdgeS005G031082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G031082FE.getD 1 dflt).l.lo = N3.frac (937255826449) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G031082FE.getD 1 dflt).l.hi = q11EdgeS005G031082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G031082FE.getD 1 dflt).l.hi = N3.frac (468627913225) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G031082FE.getD 1 dflt).a.lo = q11EdgeS005G031082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G031082FE.getD 1 dflt).a.lo = N3.frac (347164294829) (274877906944) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G031082FE.getD 1 dflt).a.hi = q11EdgeS005G031082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G031082FE.getD 1 dflt).a.hi = N3.frac (694328589659) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-47173557577987500 : Int) * (468627913225 : Int) * (25031793133509078566322569216 : Int) = (-5526711461792916830033671875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) = N3.frac (-5526711461792916830033671875) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-47173557577987500 : Int) * (937255826449 : Int) * (50063586267018157132645138432 : Int) = (-11053422923574040270672846875 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) = N3.frac (-11053422923574040270672846875) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-19064852939415064581 : Int) * (694328589659 : Int) * (10012717253403631426529027686400 : Int) = (-13237272453480302362944133767879 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi) = N3.frac (-13237272453480302362944133767879) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-19064852939415064581 : Int) * (347164294829 : Int) * (5006358626701815713264513843200 : Int) = (-6618636226730618755002359351649 : Int) * 18213026584641977800 * 274877906944 := by decide +kernel
  have hBridge542 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo) = N3.frac (-6618636226730618755002359351649) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-5526711461792916830033671875 : Int) * 10012717253403631426529027686400 + (-13237272453480302362944133767879 : Int) * 25031793133509078566322569216) * (10012717253403631426529027686400 : Int) = (-15447957038197469094957602517879 : Int) * 25031793133509078566322569216 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) = N3.frac (-15447957038197469094957602517879) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-11053422923574040270672846875 : Int) * 5006358626701815713264513843200 + (-6618636226730618755002359351649 : Int) * 50063586267018157132645138432) * (5006358626701815713264513843200 : Int) = (-7723978519088022782069644039149 : Int) * 50063586267018157132645138432 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) = N3.frac (-7723978519088022782069644039149) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G031082F02.g.lo = N3.frac (482965376021) (1099511627776) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G031082F02.g.hi = N3.frac (482965376033) (1099511627776) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G031082F02.l.lo = N3.frac (252181490499) (274877906944) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G031082F02.l.hi = N3.frac (63045372625) (68719476736) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G031082F02.a.lo = N3.frac (380521346267) (274877906944) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G031082F02.a.hi = N3.frac (761042692535) (549755813888) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G031082FE.getD 2 dflt).g.lo = q11EdgeS005G031082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G031082FE.getD 2 dflt).g.lo = N3.frac (482965376021) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G031082FE.getD 2 dflt).g.hi = q11EdgeS005G031082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G031082FE.getD 2 dflt).g.hi = N3.frac (482965376033) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G031082FE.getD 2 dflt).l.lo = q11EdgeS005G031082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G031082FE.getD 2 dflt).l.lo = N3.frac (252181490499) (274877906944) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G031082FE.getD 2 dflt).l.hi = q11EdgeS005G031082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G031082FE.getD 2 dflt).l.hi = N3.frac (63045372625) (68719476736) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G031082FE.getD 2 dflt).a.lo = q11EdgeS005G031082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G031082FE.getD 2 dflt).a.lo = N3.frac (380521346267) (274877906944) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G031082FE.getD 2 dflt).a.hi = q11EdgeS005G031082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G031082FE.getD 2 dflt).a.hi = N3.frac (761042692535) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-47173557577987500 : Int) * (63045372625 : Int) * (1564487070844317410395160576 : Int) = (-743518628887778608773046875 : Int) * 91065132923209889 * 68719476736 := by decide +kernel
  have hBridge575 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) = N3.frac (-743518628887778608773046875) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-47173557577987500 : Int) * (252181490499 : Int) * (6257948283377269641580642304 : Int) = (-2974074515539321045697690625 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge580 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) = N3.frac (-2974074515539321045697690625) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-19064852939415064581 : Int) * (761042692535 : Int) * (2002543450680726285305805537280 : Int) = (-2901833402759249995333030320567 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi) = N3.frac (-2901833402759249995333030320567) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-19064852939415064581 : Int) * (380521346267 : Int) * (5006358626701815713264513843200 : Int) = (-7254583506888592561862868269127 : Int) * 18213026584641977800 * 274877906944 := by decide +kernel
  have hBridge590 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo) = N3.frac (-7254583506888592561862868269127) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-743518628887778608773046875 : Int) * 2002543450680726285305805537280 + (-2901833402759249995333030320567 : Int) * 1564487070844317410395160576) * (2002543450680726285305805537280 : Int) = (-3853537247735606614562530320567 : Int) * 1564487070844317410395160576 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) = N3.frac (-3853537247735606614562530320567) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-2974074515539321045697690625 : Int) * 5006358626701815713264513843200 + (-7254583506888592561862868269127 : Int) * 6257948283377269641580642304) * (5006358626701815713264513843200 : Int) = (-9633843119320049398421020769127 : Int) * 6257948283377269641580642304 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) = N3.frac (-9633843119320049398421020769127) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G031082F03.g.lo = N3.frac (842200161463) (549755813888) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G031082F03.g.hi = N3.frac (1684400322973) (1099511627776) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G031082F03.l.lo = N3.frac (2748842783495) (2199023255552) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G031082F03.l.hi = N3.frac (2748842783521) (2199023255552) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G031082F03.a.lo = N3.frac (1580511574355) (1099511627776) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G031082F03.a.hi = N3.frac (1580511574357) (1099511627776) := by simp only [q11EdgeS005G031082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G031082FE.getD 3 dflt).g.lo = q11EdgeS005G031082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G031082FE.getD 3 dflt).g.lo = N3.frac (842200161463) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G031082FE.getD 3 dflt).g.hi = q11EdgeS005G031082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G031082FE.getD 3 dflt).g.hi = N3.frac (1684400322973) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G031082FE.getD 3 dflt).l.lo = q11EdgeS005G031082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G031082FE.getD 3 dflt).l.lo = N3.frac (2748842783495) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G031082FE.getD 3 dflt).l.hi = q11EdgeS005G031082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G031082FE.getD 3 dflt).l.hi = N3.frac (2748842783521) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G031082FE.getD 3 dflt).a.lo = q11EdgeS005G031082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G031082FE.getD 3 dflt).a.lo = N3.frac (1580511574355) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G031082FE.getD 3 dflt).a.hi = q11EdgeS005G031082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G031082FE.getD 3 dflt).a.hi = N3.frac (1580511574357) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-47173557577987500 : Int) * (2748842783521 : Int) * (50063586267018157132645138432 : Int) = (-32418173330315830634335996875 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) = N3.frac (-32418173330315830634335996875) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-47173557577987500 : Int) * (2748842783495 : Int) * (50063586267018157132645138432 : Int) = (-32418173330009202510079078125 : Int) * 91065132923209889 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) = N3.frac (-32418173330009202510079078125) (50063586267018157132645138432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-19064852939415064581 : Int) * (1580511574357 : Int) * (20025434506807262853058055372800 : Int) = (-30132220734159582859599138549417 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi) = N3.frac (-30132220734159582859599138549417) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-19064852939415064581 : Int) * (1580511574355 : Int) * (4005086901361452570611611074560 : Int) = (-6026444146824290630744061684051 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo) = N3.frac (-6026444146824290630744061684051) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-32418173330315830634335996875 : Int) * 20025434506807262853058055372800 + (-30132220734159582859599138549417 : Int) * 50063586267018157132645138432) * (20025434506807262853058055372800 : Int) = (-43099490066285915113333537299417 : Int) * 50063586267018157132645138432 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) = N3.frac (-43099490066285915113333537299417) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (50063586267018157132645138432 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-32418173330009202510079078125 : Int) * 4005086901361452570611611074560 + (-6026444146824290630744061684051 : Int) * 50063586267018157132645138432) * (4005086901361452570611611074560 : Int) = (-8619898013225026831550387934051 : Int) * 50063586267018157132645138432 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) = N3.frac (-8619898013225026831550387934051) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G031082F04.g.lo = N3.frac (3202129909567) (1099511627776) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G031082F04.g.hi = N3.frac (1601064954789) (549755813888) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G031082F04.l.lo = N3.frac (103107590839) (68719476736) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G031082F04.l.hi = N3.frac (824860726713) (549755813888) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G031082F04.a.lo = N3.frac (1613116329395) (1099511627776) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G031082F04.a.hi = N3.frac (1613116329397) (1099511627776) := by simp only [q11EdgeS005G031082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G031082FE.getD 4 dflt).g.lo = q11EdgeS005G031082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G031082FE.getD 4 dflt).g.lo = N3.frac (3202129909567) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G031082FE.getD 4 dflt).g.hi = q11EdgeS005G031082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G031082FE.getD 4 dflt).g.hi = N3.frac (1601064954789) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G031082FE.getD 4 dflt).l.lo = q11EdgeS005G031082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G031082FE.getD 4 dflt).l.lo = N3.frac (103107590839) (68719476736) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G031082FE.getD 4 dflt).l.hi = q11EdgeS005G031082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G031082FE.getD 4 dflt).l.hi = N3.frac (824860726713) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G031082FE.getD 4 dflt).a.lo = q11EdgeS005G031082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G031082FE.getD 4 dflt).a.lo = N3.frac (1613116329395) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G031082FE.getD 4 dflt).a.hi = q11EdgeS005G031082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G031082FE.getD 4 dflt).a.hi = N3.frac (1613116329397) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-47173557577987500 : Int) * (824860726713 : Int) * (12515896566754539283161284608 : Int) = (-9727903746354079355507521875 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) = N3.frac (-9727903746354079355507521875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-47173557577987500 : Int) * (103107590839 : Int) * (1564487070844317410395160576 : Int) = (-1215987968292785745764128125 : Int) * 91065132923209889 * 68719476736 := by decide +kernel
  have hBridge676 : (q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) = N3.frac (-1215987968292785745764128125) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-19064852939415064581 : Int) * (1613116329397 : Int) * (20025434506807262853058055372800 : Int) = (-30753825594122835001148423787657 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi) = N3.frac (-30753825594122835001148423787657) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-19064852939415064581 : Int) * (1613116329395 : Int) * (4005086901361452570611611074560 : Int) = (-6150765118816941059053918731699 : Int) * 18213026584641977800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo) = N3.frac (-6150765118816941059053918731699) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-9727903746354079355507521875 : Int) * 20025434506807262853058055372800 + (-30753825594122835001148423787657 : Int) * 12515896566754539283161284608) * (20025434506807262853058055372800 : Int) = (-46318471588289361969960458787657 : Int) * 12515896566754539283161284608 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) = N3.frac (-46318471588289361969960458787657) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-1215987968292785745764128125 : Int) * 4005086901361452570611611074560 + (-6150765118816941059053918731699 : Int) * 1564487070844317410395160576) * (4005086901361452570611611074560 : Int) = (-9263694317646472568210086731699 : Int) * 1564487070844317410395160576 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) = N3.frac (-9263694317646472568210086731699) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G031082E0.g.lo = N3.frac (8541438877) (274877906944) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G031082E0.g.hi = N3.frac (17082877755) (549755813888) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G031082E0.l.lo = N3.frac (-840100189841) (1099511627776) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G031082E0.l.hi = N3.frac (-52506261865) (68719476736) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G031082E0.a.lo = N3.frac (-47904080165) (549755813888) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G031082E0.a.hi = N3.frac (-11976020041) (137438953472) := by simp only [q11EdgeS005G031082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-47173557577987500 : Int) * (-52506261865 : Int) * (1564487070844317410395160576 : Int) = (619226791823366708674171875 : Int) * 91065132923209889 * 68719476736 := by decide +kernel
  have hBridge707 : (q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) = N3.frac (619226791823366708674171875) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-47173557577987500 : Int) * (-840100189841 : Int) * (25031793133509078566322569216 : Int) = (9907628669185660728181246875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) = N3.frac (9907628669185660728181246875) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-19064852939415064581 : Int) * (-11976020041 : Int) * (2503179313350907856632256921600 : Int) = (228321060881152572239365267821 : Int) * 18213026584641977800 * 137438953472 := by decide +kernel
  have hBridge717 : (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi) = N3.frac (228321060881152572239365267821) (2503179313350907856632256921600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-19064852939415064581 : Int) * (-47904080165 : Int) * (2002543450680726285305805537280 : Int) = (182656848708735028379375227173 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo) = N3.frac (182656848708735028379375227173) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((619226791823366708674171875 : Int) * 2503179313350907856632256921600 + (228321060881152572239365267821 : Int) * 1564487070844317410395160576) * (2503179313350907856632256921600 : Int) = (1219083927798539306118040267821 : Int) * 1564487070844317410395160576 * 2503179313350907856632256921600 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) = N3.frac (1219083927798539306118040267821) (2503179313350907856632256921600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((9907628669185660728181246875 : Int) * 2002543450680726285305805537280 + (182656848708735028379375227173 : Int) * 25031793133509078566322569216) * (2002543450680726285305805537280 : Int) = (975267142243587886633874977173 : Int) * 25031793133509078566322569216 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) = N3.frac (975267142243587886633874977173) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G031082E2.g.lo = N3.frac (-100429999885) (1099511627776) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G031082E2.g.hi = N3.frac (-100429999881) (1099511627776) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G031082E2.l.lo = N3.frac (405950166019) (549755813888) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G031082E2.l.hi = N3.frac (811900332039) (1099511627776) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G031082E2.a.lo = N3.frac (-740634472399) (549755813888) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G031082E2.a.hi = N3.frac (-370317236199) (274877906944) := by simp only [q11EdgeS005G031082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-47173557577987500 : Int) * (811900332039 : Int) * (25031793133509078566322569216 : Int) = (-9575056765257233971847878125 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge743 : (q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) = N3.frac (-9575056765257233971847878125) (25031793133509078566322569216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-47173557577987500 : Int) * (405950166019 : Int) * (12515896566754539283161284608 : Int) = (-4787528382622720291226690625 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge748 : (q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) = N3.frac (-4787528382622720291226690625) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-19064852939415064581 : Int) * (-370317236199 : Int) * (5006358626701815713264513843200 : Int) = (7060043649064567907341015967619 : Int) * 18213026584641977800 * 274877906944 := by decide +kernel
  have hBridge753 : (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi) = N3.frac (7060043649064567907341015967619) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (18213026584641977800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-19064852939415064581 : Int) * (-740634472399 : Int) * (10012717253403631426529027686400 : Int) = (14120087298148200667621446999819 : Int) * 18213026584641977800 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo) = N3.frac (14120087298148200667621446999819) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (25031793133509078566322569216 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-9575056765257233971847878125 : Int) * 5006358626701815713264513843200 + (7060043649064567907341015967619 : Int) * 25031793133509078566322569216) * (5006358626701815713264513843200 : Int) = (5145032296013121112971440342619 : Int) * 25031793133509078566322569216 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)) = N3.frac (5145032296013121112971440342619) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-4787528382622720291226690625 : Int) * 10012717253403631426529027686400 + (14120087298148200667621446999819 : Int) * 12515896566754539283161284608) * (10012717253403631426529027686400 : Int) = (10290064592050024434640094499819 : Int) * 12515896566754539283161284608 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)) = N3.frac (10290064592050024434640094499819) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((17976509619863339689976136170307 : Int) * 20025434506807262853058055372800 - (20220633982737345304922967339231 : Int) * 20025434506807262853058055372800) * (5006358626701815713264513843200 : Int) = (-561031090718501403736707792231 : Int) * 20025434506807262853058055372800 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))) = N3.frac (-561031090718501403736707792231) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((17976509619910904107370563799469 : Int) * 20025434506807262853058055372800 - (20220633982642607329950552210069 : Int) * 20025434506807262853058055372800) * (100127172534036314265290276864 : Int) = (-11220621813658516112899942053 : Int) * 20025434506807262853058055372800 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))) = N3.frac (-11220621813658516112899942053) (100127172534036314265290276864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-561031090718501403736707792231 : Int) * (156448707084431741039516057600000000000000 : Int) = (-1309072545009836608718984848539 : Int) * 93750000000 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)))) = N3.frac (-1309072545009836608718984848539) (156448707084431741039516057600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (3128974141688634820790321152000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-11220621813658516112899942053 : Int) * (3128974141688634820790321152000000000000 : Int) = (-26181450898536537596766531457 : Int) * 93750000000 * 100127172534036314265290276864 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)))) = N3.frac (-26181450898536537596766531457) (3128974141688634820790321152000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 156448707084431741039516057600000000000000 + (-1309072545009836608718984848539 : Int) * 1) * (156448707084431741039516057600000000000000 : Int) = (-1309072545009836608718984848539 : Int) * 1 * 156448707084431741039516057600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) = N3.frac (-1309072545009836608718984848539) (156448707084431741039516057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (3128974141688634820790321152000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (3128974141688634820790321152000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 3128974141688634820790321152000000000000 + (-26181450898536537596766531457 : Int) * 1) * (3128974141688634820790321152000000000000 : Int) = (-26181450898536537596766531457 : Int) * 1 * 3128974141688634820790321152000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) = N3.frac (-26181450898536537596766531457) (3128974141688634820790321152000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((20220633982642607329950552210069 : Int) * 10012717253403631426529027686400 - (10787872655830022085417193970721 : Int) * 20025434506807262853058055372800) * (20025434506807262853058055372800 : Int) = (-1355111329017436840883835731373 : Int) * 20025434506807262853058055372800 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))) = N3.frac (-1355111329017436840883835731373) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (500635862670181571326451384320 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((20220633982737345304922967339231 : Int) * 500635862670181571326451384320 - (539393632790311993835999007807 : Int) * 20025434506807262853058055372800) * (20025434506807262853058055372800 : Int) = (-1355111328875134448516992973049 : Int) * 20025434506807262853058055372800 * 500635862670181571326451384320 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))) = N3.frac (-1355111328875134448516992973049) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-1355111329017436840883835731373 : Int) * (1 : Int) = (0 : Int) * 1 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1355111328875134448516992973049 : Int) * (1 : Int) = (0 : Int) * 1 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-1309072545009836608718984848539 : Int) * 1 + (0 : Int) * 156448707084431741039516057600000000000000) * (156448707084431741039516057600000000000000 : Int) = (-1309072545009836608718984848539 : Int) * 156448707084431741039516057600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) = N3.frac (-1309072545009836608718984848539) (156448707084431741039516057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (3128974141688634820790321152000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (3128974141688634820790321152000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-26181450898536537596766531457 : Int) * 1 + (0 : Int) * 3128974141688634820790321152000000000000) * (3128974141688634820790321152000000000000 : Int) = (-26181450898536537596766531457 : Int) * 3128974141688634820790321152000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) = N3.frac (-26181450898536537596766531457) (3128974141688634820790321152000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (500635862670181571326451384320 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((539393632790311993835999007807 : Int) * 20025434506807262853058055372800 - (22333754690897777263203194391987 : Int) * 500635862670181571326451384320) * (20025434506807262853058055372800 : Int) = (-758009379285297509763234079707 : Int) * 500635862670181571326451384320 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))) = N3.frac (-758009379285297509763234079707) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((10787872655830022085417193970721 : Int) * 801017380272290514122322214912 - (893350187629291158074551920513 : Int) * 10012717253403631426529027686400) * (20025434506807262853058055372800 : Int) = (-758009379072234781029410071383 : Int) * 10012717253403631426529027686400 * 801017380272290514122322214912 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))) = N3.frac (-758009379072234781029410071383) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-758009379285297509763234079707 : Int) * (100127172534036314265290276864000000000000 : Int) = (-1088528315577212957592105762762809035957 : Int) * 15000000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)))) = N3.frac (-1088528315577212957592105762762809035957) (100127172534036314265290276864000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-758009379072234781029410071383 : Int) * (100127172534036314265290276864000000000000 : Int) = (-1088528315271247332945629101808759552633 : Int) * 15000000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)))) = N3.frac (-1088528315271247332945629101808759552633) (100127172534036314265290276864000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-1309072545009836608718984848539 : Int) * 100127172534036314265290276864000000000000 + (-1088528315577212957592105762762809035957 : Int) * 156448707084431741039516057600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-27213207910375484659960029808573983475549 : Int) * 156448707084431741039516057600000000000000 * 100127172534036314265290276864000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) = N3.frac (-27213207910375484659960029808573983475549) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (3128974141688634820790321152000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-26181450898536537596766531457 : Int) * 100127172534036314265290276864000000000000 + (-1088528315271247332945629101808759552633 : Int) * 3128974141688634820790321152000000000000) * (100127172534036314265290276864000000000000 : Int) = (-1088528316109053761698798304905288559257 : Int) * 3128974141688634820790321152000000000000 * 100127172534036314265290276864000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) = N3.frac (-1088528316109053761698798304905288559257) (100127172534036314265290276864000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((893350187629291158074551920513 : Int) * 801017380272290514122322214912 - (908159438615928416689424414649 : Int) * 801017380272290514122322214912) * (100127172534036314265290276864 : Int) = (-1851156373329657326859061767 : Int) * 801017380272290514122322214912 * 801017380272290514122322214912 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))) = N3.frac (-1851156373329657326859061767) (100127172534036314265290276864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((22333754690897777263203194391987 : Int) * 20025434506807262853058055372800 - (22703985965350645999841182737063 : Int) * 20025434506807262853058055372800) * (5006358626701815713264513843200 : Int) = (-92557818613217184159497086269 : Int) * 20025434506807262853058055372800 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))) = N3.frac (-92557818613217184159497086269) (5006358626701815713264513843200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (12515896566754539283161284608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-1851156373329657326859061767 : Int) * (12515896566754539283161284608000000000000 : Int) = (-127692232591560568409452636007977817581 : Int) * 375000000000 * 100127172534036314265290276864 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)))) = N3.frac (-127692232591560568409452636007977817581) (12515896566754539283161284608000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-92557818613217184159497086269 : Int) * (625794828337726964158064230400000000000000 : Int) = (-6384611625903777030092245109468036560767 : Int) * 375000000000 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)))) = N3.frac (-6384611625903777030092245109468036560767) (625794828337726964158064230400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (12515896566754539283161284608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-27213207910375484659960029808573983475549 : Int) * 12515896566754539283161284608000000000000 + (-127692232591560568409452636007977817581 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-52751654428687598341850557010169546991749 : Int) * 2503179313350907856632256921600000000000000 * 12515896566754539283161284608000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) = N3.frac (-52751654428687598341850557010169546991749) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1088528316109053761698798304905288559257 : Int) * 625794828337726964158064230400000000000000 + (-6384611625903777030092245109468036560767 : Int) * 100127172534036314265290276864000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-52751654406341452162838938060504360224493 : Int) * 100127172534036314265290276864000000000000 * 625794828337726964158064230400000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) = N3.frac (-52751654406341452162838938060504360224493) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((22703985965350645999841182737063 : Int) * 2002543450680726285305805537280 - (2282387758821753113536925896647 : Int) * 20025434506807262853058055372800) * (20025434506807262853058055372800 : Int) = (-119891622866885135528076229407 : Int) * 20025434506807262853058055372800 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))) = N3.frac (-119891622866885135528076229407) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((908159438615928416689424414649 : Int) * 5006358626701815713264513843200 - (5705969397042491679493707834327 : Int) * 801017380272290514122322214912) * (20025434506807262853058055372800 : Int) = (-119891622771756300739220971083 : Int) * 801017380272290514122322214912 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))) = N3.frac (-119891622771756300739220971083) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (50063586267018157132645138432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-119891622866885135528076229407 : Int) * (50063586267018157132645138432000000000000 : Int) = (-208494882616842014366360318714387931553 : Int) * 7500000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)))) = N3.frac (-208494882616842014366360318714387931553) (50063586267018157132645138432000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (50063586267018157132645138432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-119891622771756300739220971083 : Int) * (50063586267018157132645138432000000000000 : Int) = (-208494882451410312229833626736187895157 : Int) * 7500000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)))) = N3.frac (-208494882451410312229833626736187895157) (50063586267018157132645138432000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (50063586267018157132645138432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-52751654428687598341850557010169546991749 : Int) * 50063586267018157132645138432000000000000 + (-208494882616842014366360318714387931553 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-63176398559529699060168572945888943569399 : Int) * 2503179313350907856632256921600000000000000 * 50063586267018157132645138432000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) = N3.frac (-63176398559529699060168572945888943569399) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (50063586267018157132645138432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-52751654406341452162838938060504360224493 : Int) * 50063586267018157132645138432000000000000 + (-208494882451410312229833626736187895157 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-63176398528911967774330619397313754982343 : Int) * 2503179313350907856632256921600000000000000 * 50063586267018157132645138432000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) = N3.frac (-63176398528911967774330619397313754982343) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((5705969397042491679493707834327 : Int) * 4005086901361452570611611074560 - (4556289824943817252535423484381 : Int) * 5006358626701815713264513843200) * (20025434506807262853058055372800 : Int) = (42428463450880455297713915403 : Int) * 5006358626701815713264513843200 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))) = N3.frac (42428463450880455297713915403) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((2282387758821753113536925896647 : Int) * 20025434506807262853058055372800 - (22781449124610196220431306042743 : Int) * 2002543450680726285305805537280) * (20025434506807262853058055372800 : Int) = (42428463607334914937952923727 : Int) * 2002543450680726285305805537280 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))) = N3.frac (42428463607334914937952923727) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (42428463450880455297713915403 : Int) * (625794828337726964158064230400000000000000 : Int) = (1137290741607164697309017417919209527331 : Int) * 93750000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)))) = N3.frac (1137290741607164697309017417919209527331) (625794828337726964158064230400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (42428463607334914937952923727 : Int) * (625794828337726964158064230400000000000000 : Int) = (1137290745800910922363585915211837708679 : Int) * 93750000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)))) = N3.frac (1137290745800910922363585915211837708679) (625794828337726964158064230400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-63176398559529699060168572945888943569399 : Int) * 625794828337726964158064230400000000000000 + (1137290741607164697309017417919209527331 : Int) * 2503179313350907856632256921600000000000000) * (100127172534036314265290276864000000000000 : Int) = (-2345089423724041610837300130968484218403 : Int) * 2503179313350907856632256921600000000000000 * 625794828337726964158064230400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) = N3.frac (-2345089423724041610837300130968484218403) (100127172534036314265290276864000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-63176398528911967774330619397313754982343 : Int) * 625794828337726964158064230400000000000000 + (1137290745800910922363585915211837708679 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-58627235545708324084876275736466404147627 : Int) * 2503179313350907856632256921600000000000000 * 625794828337726964158064230400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) = N3.frac (-58627235545708324084876275736466404147627) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((22781449124610196220431306042743 : Int) * 5006358626701815713264513843200 - (5658287500091736635538066730833 : Int) * 20025434506807262853058055372800) * (20025434506807262853058055372800 : Int) = (148299124243249678279039119411 : Int) * 20025434506807262853058055372800 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))) = N3.frac (148299124243249678279039119411) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((4556289824943817252535423484381 : Int) * 2002543450680726285305805537280 - (2263315000029579534596884554417 : Int) * 4005086901361452570611611074560) * (4005086901361452570611611074560 : Int) = (29659824884658183341654375547 : Int) * 4005086901361452570611611074560 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))) = N3.frac (29659824884658183341654375547) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (148299124243249678279039119411 : Int) * (625794828337726964158064230400000000000000 : Int) = (4634347632552119404805555922167403626863 : Int) * 93750000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)))) = N3.frac (4634347632552119404805555922167403626863) (625794828337726964158064230400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (125158965667545392831612846080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (29659824884658183341654375547 : Int) * (125158965667545392831612846080000000000000 : Int) = (926869527635681621131813174729865208151 : Int) * 93750000000 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)))) = N3.frac (926869527635681621131813174729865208151) (125158965667545392831612846080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (100127172534036314265290276864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2345089423724041610837300130968484218403 : Int) * 625794828337726964158064230400000000000000 + (4634347632552119404805555922167403626863 : Int) * 100127172534036314265290276864000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-40089845062892562651710279585542490952623 : Int) * 100127172534036314265290276864000000000000 * 625794828337726964158064230400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) = N3.frac (-40089845062892562651710279585542490952623) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (125158965667545392831612846080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-58627235545708324084876275736466404147627 : Int) * 125158965667545392831612846080000000000000 + (926869527635681621131813174729865208151 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-40089844992994691662240012241869099984607 : Int) * 2503179313350907856632256921600000000000000 * 125158965667545392831612846080000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) = N3.frac (-40089844992994691662240012241869099984607) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((2263315000029579534596884554417 : Int) * 20025434506807262853058055372800 - (22415617173302015698428598864887 : Int) * 2002543450680726285305805537280) * (20025434506807262853058055372800 : Int) = (217532826993779647540246679283 : Int) * 2002543450680726285305805537280 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) = N3.frac (217532826993779647540246679283) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((5658287500091736635538066730833 : Int) * 801017380272290514122322214912 - (896624686930178051241366849429 : Int) * 5006358626701815713264513843200) * (20025434506807262853058055372800 : Int) = (217532827112495261118095687607 : Int) * 5006358626701815713264513843200 * 801017380272290514122322214912 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) = N3.frac (217532827112495261118095687607) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (217532826993779647540246679283 : Int) * (625794828337726964158064230400000000000000 : Int) = (6797900843483103043301448845080334440239 : Int) * 93750000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo)))) = N3.frac (6797900843483103043301448845080334440239) (625794828337726964158064230400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (217532827112495261118095687607 : Int) * (625794828337726964158064230400000000000000 : Int) = (6797900847192965967569658484012718104131 : Int) * 93750000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi)))) = N3.frac (6797900847192965967569658484012718104131) (625794828337726964158064230400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-40089845062892562651710279585542490952623 : Int) * 625794828337726964158064230400000000000000 + (6797900843483103043301448845080334440239 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-12898241688960150478504484205221153191667 : Int) * 2503179313350907856632256921600000000000000 * 625794828337726964158064230400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))))) = N3.frac (-12898241688960150478504484205221153191667) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (625794828337726964158064230400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-40089844992994691662240012241869099984607 : Int) * 625794828337726964158064230400000000000000 + (6797900847192965967569658484012718104131 : Int) * 2503179313350907856632256921600000000000000) * (2503179313350907856632256921600000000000000 : Int) = (-12898241604222827791961378305818227568083 : Int) * 2503179313350907856632256921600000000000000 * 625794828337726964158064230400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))))) = N3.frac (-12898241604222827791961378305818227568083) (2503179313350907856632256921600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-15447957038197469094957602517879 : Int) * 20025434506807262853058055372800 - (-11939554532775339885770694828141 : Int) * 10012717253403631426529027686400) * (20025434506807262853058055372800 : Int) = (-18956359543619598304144510207617 : Int) * 10012717253403631426529027686400 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))) = N3.frac (-18956359543619598304144510207617) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-7723978519088022782069644039149 : Int) * 5006358626701815713264513843200 - (-2984888633210492289026134380471 : Int) * 5006358626701815713264513843200) * (2503179313350907856632256921600 : Int) = (-2369544942938765246521754829339 : Int) * 5006358626701815713264513843200 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))) = N3.frac (-2369544942938765246521754829339) (2503179313350907856632256921600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-18956359543619598304144510207617 : Int) * (1251589656675453928316128460800000000000000 : Int) = (-921968711178269491568762059564308497868349 : Int) * 187500000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)))) = N3.frac (-921968711178269491568762059564308497868349) (1251589656675453928316128460800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-2369544942938765246521754829339 : Int) * (156448707084431741039516057600000000000000 : Int) = (-115246088896618119882146849479469442822383 : Int) * 187500000000 * 2503179313350907856632256921600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)))) = N3.frac (-115246088896618119882146849479469442822383) (156448707084431741039516057600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 1251589656675453928316128460800000000000000 + (-921968711178269491568762059564308497868349 : Int) * 1) * (1251589656675453928316128460800000000000000 : Int) = (-921968711178269491568762059564308497868349 : Int) * 1 * 1251589656675453928316128460800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) = N3.frac (-921968711178269491568762059564308497868349) (1251589656675453928316128460800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 156448707084431741039516057600000000000000 + (-115246088896618119882146849479469442822383 : Int) * 1) * (156448707084431741039516057600000000000000 : Int) = (-115246088896618119882146849479469442822383 : Int) * 1 * 156448707084431741039516057600000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) = N3.frac (-115246088896618119882146849479469442822383) (156448707084431741039516057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-3853537247735606614562530320567 : Int) * 5006358626701815713264513843200 - (-7723978519088022782069644039149 : Int) * 2002543450680726285305805537280) * (10012717253403631426529027686400 : Int) = (-3819729200501987508673363524537 : Int) * 2002543450680726285305805537280 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))) = N3.frac (-3819729200501987508673363524537) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (400508690136145257061161107456 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-9633843119320049398421020769127 : Int) * 10012717253403631426529027686400 - (-15447957038197469094957602517879 : Int) * 5006358626701815713264513843200) * (400508690136145257061161107456 : Int) = (-152789168017705188075377560815 : Int) * 5006358626701815713264513843200 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))) = N3.frac (-152789168017705188075377560815) (400508690136145257061161107456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (1001271725340363142652902768640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-3819729200501987508673363524537 : Int) * (1001271725340363142652902768640000000000000 : Int) = (-83025465300537533397629592563294713444999 : Int) * 300000000000 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)))) = N3.frac (-83025465300537533397629592563294713444999) (1001271725340363142652902768640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (400508690136145257061161107456 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (8010173802722905141223222149120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-152789168017705188075377560815 : Int) * (8010173802722905141223222149120000000000 : Int) = (-664203722393978677834394682146886295901 : Int) * 300000000000 * 400508690136145257061161107456 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)))) = N3.frac (-664203722393978677834394682146886295901) (8010173802722905141223222149120000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (1001271725340363142652902768640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (5006358626701815713264513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-921968711178269491568762059564308497868349 : Int) * 1001271725340363142652902768640000000000000 + (-83025465300537533397629592563294713444999 : Int) * 1251589656675453928316128460800000000000000) * (5006358626701815713264513843200000000000000 : Int) = (-4103002171215765633263196201073707558698391 : Int) * 1251589656675453928316128460800000000000000 * 1001271725340363142652902768640000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))))) = N3.frac (-4103002171215765633263196201073707558698391) (5006358626701815713264513843200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (156448707084431741039516057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (8010173802722905141223222149120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (5006358626701815713264513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-115246088896618119882146849479469442822383 : Int) * 8010173802722905141223222149120000000000 + (-664203722393978677834394682146886295901 : Int) * 156448707084431741039516057600000000000000) * (5006358626701815713264513843200000000000000 : Int) = (-4103002171188016509875195859684826105254381 : Int) * 156448707084431741039516057600000000000000 * 8010173802722905141223222149120000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))))) = N3.frac (-4103002171188016509875195859684826105254381) (5006358626701815713264513843200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-43099490066285915113333537299417 : Int) * 5006358626701815713264513843200 - (-9633843119320049398421020769127 : Int) * 20025434506807262853058055372800) * (20025434506807262853058055372800 : Int) = (-4564117589005717519649454222909 : Int) * 20025434506807262853058055372800 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo))) = N3.frac (-4564117589005717519649454222909) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-8619898013225026831550387934051 : Int) * 2002543450680726285305805537280 - (-3853537247735606614562530320567 : Int) * 4005086901361452570611611074560) * (4005086901361452570611611074560 : Int) = (-912823517753813602425327292917 : Int) * 4005086901361452570611611074560 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi))) = N3.frac (-912823517753813602425327292917) (4005086901361452570611611074560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-4564117589005717519649454222909 : Int) * (10012717253403631426529027686400000000000000 : Int) = (-10174233207089847293384750139244376095401 : Int) * 500000000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)))) = N3.frac (-10174233207089847293384750139244376095401) (10012717253403631426529027686400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (2002543450680726285305805537280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-912823517753813602425327292917 : Int) * (2002543450680726285305805537280000000000000 : Int) = (-2034846641312462655623498072687907754113 : Int) * 500000000000 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)))) = N3.frac (-2034846641312462655623498072687907754113) (2002543450680726285305805537280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (5006358626701815713264513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-4103002171215765633263196201073707558698391 : Int) * 10012717253403631426529027686400000000000000 + (-10174233207089847293384750139244376095401 : Int) * 5006358626701815713264513843200000000000000) * (10012717253403631426529027686400000000000000 : Int) = (-8216178575638621113819777152286659493492183 : Int) * 5006358626701815713264513843200000000000000 * 10012717253403631426529027686400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo))))) = N3.frac (-8216178575638621113819777152286659493492183) (10012717253403631426529027686400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (5006358626701815713264513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (2002543450680726285305805537280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-4103002171188016509875195859684826105254381 : Int) * 2002543450680726285305805537280000000000000 + (-2034846641312462655623498072687907754113 : Int) * 5006358626701815713264513843200000000000000) * (10012717253403631426529027686400000000000000 : Int) = (-8216178575582595333028509209733091749279327 : Int) * 5006358626701815713264513843200000000000000 * 2002543450680726285305805537280000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi))))) = N3.frac (-8216178575582595333028509209733091749279327) (10012717253403631426529027686400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-46318471588289361969960458787657 : Int) * 4005086901361452570611611074560 - (-8619898013225026831550387934051 : Int) * 20025434506807262853058055372800) * (10012717253403631426529027686400 : Int) = (-1609490761082113906104259558701 : Int) * 20025434506807262853058055372800 * 4005086901361452570611611074560 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo))) = N3.frac (-1609490761082113906104259558701) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (4005086901361452570611611074560 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-9263694317646472568210086731699 : Int) * 20025434506807262853058055372800 - (-43099490066285915113333537299417 : Int) * 4005086901361452570611611074560) * (10012717253403631426529027686400 : Int) = (-1609490760973223863858448179539 : Int) * 4005086901361452570611611074560 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi))) = N3.frac (-1609490760973223863858448179539) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1609490761082113906104259558701 : Int) * (1 : Int) = (0 : Int) * 1 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-1609490760973223863858448179539 : Int) * (1 : Int) = (0 : Int) * 1 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-8216178575638621113819777152286659493492183 : Int) * 1 + (0 : Int) * 10012717253403631426529027686400000000000000) * (10012717253403631426529027686400000000000000 : Int) = (-8216178575638621113819777152286659493492183 : Int) * 10012717253403631426529027686400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo))))) = N3.frac (-8216178575638621113819777152286659493492183) (10012717253403631426529027686400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-8216178575582595333028509209733091749279327 : Int) * 1 + (0 : Int) * 10012717253403631426529027686400000000000000) * (10012717253403631426529027686400000000000000 : Int) = (-8216178575582595333028509209733091749279327 : Int) * 10012717253403631426529027686400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi))))) = N3.frac (-8216178575582595333028509209733091749279327) (10012717253403631426529027686400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1001271725340363142652902768640 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((17976509619863339689976136170307 : Int) * 20025434506807262853058055372800 - (22415617173302015698428598864887 : Int) * 20025434506807262853058055372800) * (1001271725340363142652902768640 : Int) = (-221955377671933800422623134729 : Int) * 20025434506807262853058055372800 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) = N3.frac (-221955377671933800422623134729) (1001271725340363142652902768640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (801017380272290514122322214912 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (625794828337726964158064230400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((17976509619910904107370563799469 : Int) * 801017380272290514122322214912 - (896624686930178051241366849429 : Int) * 20025434506807262853058055372800) * (625794828337726964158064230400 : Int) = (-138722111041985849176987732383 : Int) * 20025434506807262853058055372800 * 801017380272290514122322214912 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) = N3.frac (-138722111041985849176987732383) (625794828337726964158064230400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((1219083927798539306118040267821 : Int) * 10012717253403631426529027686400 - (10290064592050024434640094499819 : Int) * 2503179313350907856632256921600) * (2002543450680726285305805537280 : Int) = (-1082745776171173442033586685707 : Int) * 2503179313350907856632256921600 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo))) = N3.frac (-1082745776171173442033586685707) (2002543450680726285305805537280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((975267142243587886633874977173 : Int) * 5006358626701815713264513843200 - (5145032296013121112971440342619 : Int) * 2002543450680726285305805537280) * (10012717253403631426529027686400 : Int) = (-5413728880808302792773505799373 : Int) * 2002543450680726285305805537280 * 5006358626701815713264513843200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi))) = N3.frac (-5413728880808302792773505799373) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1001271725340363142652902768640 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (400508690136145257061161107456 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-221955377671933800422623134729 : Int) * 2002543450680726285305805537280 + (-1082745776171173442033586685707 : Int) * 1001271725340363142652902768640) * (400508690136145257061161107456 : Int) = (-305331306303008208575766591033 : Int) * 1001271725340363142652902768640 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)))) = N3.frac (-305331306303008208575766591033) (400508690136145257061161107456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (625794828337726964158064230400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-138722111041985849176987732383 : Int) * 10012717253403631426529027686400 + (-5413728880808302792773505799373 : Int) * 625794828337726964158064230400) * (10012717253403631426529027686400 : Int) = (-7633282657480076379605309517501 : Int) * 625794828337726964158064230400 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)))) = N3.frac (-7633282657480076379605309517501) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (477443564100438662840320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-47173557577987500 : Int) * (157148464642155793327314923 : Int) * (477443564100438662840320000000000000000 : Int) = (-593060171607125530141146541829003604597 : Int) * 91065132923209889 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-593060171607125530141146541829003604597) (477443564100438662840320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (3819548512803509302722560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-47173557577987500 : Int) * (1257187716482548928405104471 : Int) * (3819548512803509302722560000000000000000 : Int) = (-4744481370386251732789149088817493394569 : Int) * 91065132923209889 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-4744481370386251732789149088817493394569) (3819548512803509302722560000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (5006358626701815713264513843200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (2002543450680726285305805537280 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-2984888633210492289026134380471 : Int) * 2002543450680726285305805537280 - (975267142243587886633874977173 : Int) * 5006358626701815713264513843200) * (10012717253403631426529027686400 : Int) = (-10846112977638924011221643646807 : Int) * 5006358626701815713264513843200 * 2002543450680726285305805537280 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo))) = N3.frac (-10846112977638924011221643646807) (10012717253403631426529027686400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (2503179313350907856632256921600 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-11939554532775339885770694828141 : Int) * 2503179313350907856632256921600 - (1219083927798539306118040267821 : Int) * 20025434506807262853058055372800) * (20025434506807262853058055372800 : Int) = (-21692225955163654334715016970709 : Int) * 20025434506807262853058055372800 * 2503179313350907856632256921600 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi))) = N3.frac (-21692225955163654334715016970709) (20025434506807262853058055372800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (477443564100438662840320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (61112776204856148843560960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-593060171607125530141146541829003604597 : Int) * 10012717253403631426529027686400 + (-10846112977638924011221643646807 : Int) * 477443564100438662840320000000000000000) * (61112776204856148843560960000000000000000 : Int) = (-142111121995246516168745734690580967247791 : Int) * 477443564100438662840320000000000000000 * 10012717253403631426529027686400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) = N3.frac (-142111121995246516168745734690580967247791) (61112776204856148843560960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (3819548512803509302722560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (20025434506807262853058055372800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (122225552409712297687121920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-4744481370386251732789149088817493394569 : Int) * 20025434506807262853058055372800 + (-21692225955163654334715016970709 : Int) * 3819548512803509302722560000000000000000) * (122225552409712297687121920000000000000000 : Int) = (-284222243910731969113284856845022337454333 : Int) * 3819548512803509302722560000000000000000 * 20025434506807262853058055372800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) = N3.frac (-284222243910731969113284856845022337454333) (122225552409712297687121920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (61112776204856148843560960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (61112776204856148843560960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-142111121995246516168745734690580967247791 : Int) * 1 + (0 : Int) * 61112776204856148843560960000000000000000) * (61112776204856148843560960000000000000000 : Int) = (-142111121995246516168745734690580967247791 : Int) * 61112776204856148843560960000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) + (0 : Rat)) = N3.frac (-142111121995246516168745734690580967247791) (61112776204856148843560960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (122225552409712297687121920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (122225552409712297687121920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-284222243910731969113284856845022337454333 : Int) * 1 + (0 : Int) * 122225552409712297687121920000000000000000) * (122225552409712297687121920000000000000000 : Int) = (-284222243910731969113284856845022337454333 : Int) * 122225552409712297687121920000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) + (0 : Rat)) = N3.frac (-284222243910731969113284856845022337454333) (122225552409712297687121920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (400508690136145257061161107456 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (122225552409712297687121920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (122225552409712297687121920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-305331306303008208575766591033 : Int) * 122225552409712297687121920000000000000000 - (-284222243910731969113284856845022337454333 : Int) * 400508690136145257061161107456) * (122225552409712297687121920000000000000000 : Int) = (191042523969628389836012337608877317923083 : Int) * 400508690136145257061161107456 * 122225552409712297687121920000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) + (0 : Rat))) = N3.frac (191042523969628389836012337608877317923083) (122225552409712297687121920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (10012717253403631426529027686400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (61112776204856148843560960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (30556388102428074421780480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-7633282657480076379605309517501 : Int) * 61112776204856148843560960000000000000000 - (-142111121995246516168745734690580967247791 : Int) * 10012717253403631426529027686400) * (30556388102428074421780480000000000000000 : Int) = (47760631012637673429815648358776201397333 : Int) * 10012717253403631426529027686400 * 61112776204856148843560960000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) + (0 : Rat))) = N3.frac (47760631012637673429815648358776201397333) (30556388102428074421780480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-12898241688960150478504484205221153191667 : Int) * (1251589656675453928316128460800000000000000 : Int) = (-12898241688960150478504484205221153191667 : Int) * 1 * 2503179313350907856632256921600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo)))))) = N3.frac (-12898241688960150478504484205221153191667) (1251589656675453928316128460800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (2503179313350907856632256921600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-12898241604222827791961378305818227568083 : Int) * (1251589656675453928316128460800000000000000 : Int) = (-12898241604222827791961378305818227568083 : Int) * 1 * 2503179313350907856632256921600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi)))))) = N3.frac (-12898241604222827791961378305818227568083) (1251589656675453928316128460800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (122225552409712297687121920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (31289741416886348207903211520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((191042523969628389836012337608877317923083 : Int) * 1251589656675453928316128460800000000000000 - (-12898241604222827791961378305818227568083 : Int) * 122225552409712297687121920000000000000000) * (31289741416886348207903211520000000000000000 : Int) = (49229342176330438492818192885518049077511323 : Int) * 122225552409712297687121920000000000000000 * 1251589656675453928316128460800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))))))) = N3.frac (49229342176330438492818192885518049077511323) (31289741416886348207903211520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (30556388102428074421780480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (1251589656675453928316128460800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (31289741416886348207903211520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((47760631012637673429815648358776201397333 : Int) * 1251589656675453928316128460800000000000000 - (-12898241688960150478504484205221153191667 : Int) * 30556388102428074421780480000000000000000) * (31289741416886348207903211520000000000000000 : Int) = (49229342199164981354093836024517359060660667 : Int) * 30556388102428074421780480000000000000000 * 1251589656675453928316128460800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))))))) = N3.frac (49229342199164981354093836024517359060660667) (31289741416886348207903211520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (31289741416886348207903211520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((49229342176330438492818192885518049077511323 : Int) * 10012717253403631426529027686400000000000000 - (-8216178575582595333028509209733091749279327 : Int) * 31289741416886348207903211520000000000000000) * (250317931335090785663225692160000000000000000 : Int) = (599239201800208391268258273327471686352073759 : Int) * 31289741416886348207903211520000000000000000 * 10012717253403631426529027686400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)))))) = N3.frac (599239201800208391268258273327471686352073759) (250317931335090785663225692160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (31289741416886348207903211520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (10012717253403631426529027686400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((49229342199164981354093836024517359060660667 : Int) * 10012717253403631426529027686400000000000000 - (-8216178575638621113819777152286659493492183 : Int) * 31289741416886348207903211520000000000000000) * (250317931335090785663225692160000000000000000 : Int) = (599239201984285378678245117003305359822589911 : Int) * 31289741416886348207903211520000000000000000 * 10012717253403631426529027686400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)))))) = N3.frac (599239201984285378678245117003305359822589911) (250317931335090785663225692160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (64032157213 : Int) * (549755813888 : Int) = (64032157213 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G031082FS48.d.lo) = N3.frac (64032157213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (32016079037 : Int) * (274877906944 : Int) = (32016079037 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G031082FS48.d.hi) = N3.frac (32016079037) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((599239201800208391268258273327471686352073759 : Int) * 274877906944 - (32016079037 : Int) * 250317931335090785663225692160000000000000000) * (250317931335090785663225692160000000000000000 : Int) = (570083716868364404688618304397471686352073759 : Int) * 250317931335090785663225692160000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G031082FS48.d.hi)) = N3.frac (570083716868364404688618304397471686352073759) (250317931335090785663225692160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((599239201984285378678245117003305359822589911 : Int) * 549755813888 - (64032157213 : Int) * 250317931335090785663225692160000000000000000) * (250317931335090785663225692160000000000000000 : Int) = (570083717444476789333023720218305359822589911 : Int) * 250317931335090785663225692160000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G031082FS48.d.lo)) = N3.frac (570083717444476789333023720218305359822589911) (250317931335090785663225692160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G031082D.lo = N3.frac (570083716868364404688618304397471686352073759) (250317931335090785663225692160000000000000000) := by simp only [q11EdgeS005G031082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G031082D.hi = N3.frac (570083717444476789333023720218305359822589911) (250317931335090785663225692160000000000000000) := by simp only [q11EdgeS005G031082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (570083716868364404688618304397471686352073759 : Int) * 250317931335090785663225692160000000000000000 = (570083716868364404688618304397471686352073759 : Int) * 250317931335090785663225692160000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.lo)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G031082FS48.d.hi)) = q11EdgeS005G031082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (250317931335090785663225692160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (570083717444476789333023720218305359822589911 : Int) * 250317931335090785663225692160000000000000000 = (570083717444476789333023720218305359822589911 : Int) * 250317931335090785663225692160000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E2.l.hi) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E2.a.hi)))) - (((q11EdgeS005G031082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * q11EdgeS005G031082E0.l.lo) + (q11EdgeS005G031082Yp * q11EdgeS005G031082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 0 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 5 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 6 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 7 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082PE.getD 8 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 0 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 1 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 2 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 4 dflt).l.hi) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G031082Xp * (q11EdgeS005G031082FE.getD 3 dflt).l.lo) + (q11EdgeS005G031082Yp * (q11EdgeS005G031082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G031082FS48.d.lo)) = q11EdgeS005G031082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G031082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S = q11EdgeS005G031082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S q11EdgeS005G031082X q11EdgeS005G031082Y q11EdgeS005G031082PE q11EdgeS005G031082FE q11EdgeS005G031082E0 q11EdgeS005G031082E2 q11LiteralS005G031082FS48 q11EdgeS005G031082W
    q11EdgeS005G031082X_exact q11EdgeS005G031082Y_exact q11EdgeS005G031082PE_exact q11EdgeS005G031082FE_exact q11EdgeS005G031082E0_exact q11EdgeS005G031082E2_exact q11LiteralS005G031082FS48_exact q11EdgeS005G031082WCore_exact
theorem q11EdgeS005G031082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S = (q11EdgeS005G031082W, q11EdgeS005G031082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S q11EdgeS005G031082X q11EdgeS005G031082Y q11EdgeS005G031082Xp q11EdgeS005G031082Yp q11EdgeS005G031082PE q11EdgeS005G031082FE q11EdgeS005G031082E0 q11EdgeS005G031082E2 q11LiteralS005G031082FS48 q11EdgeS005G031082W q11EdgeS005G031082D
    q11EdgeS005G031082X_exact q11EdgeS005G031082Y_exact q11EdgeS005G031082Xp_exact q11EdgeS005G031082Yp_exact q11EdgeS005G031082PE_exact q11EdgeS005G031082FE_exact q11EdgeS005G031082E0_exact q11EdgeS005G031082E2_exact q11LiteralS005G031082FS48_exact q11EdgeS005G031082WCore_exact q11EdgeS005G031082DCore_exact
def q11EdgeS005G031082TAtanMagnitude : Rat := ((295226833 : Rat) / 62500000)
def q11EdgeS005G031082TAtanReduced : Rat := ((62500000 : Rat) / 295226833)
def q11EdgeS005G031082TAtanRatio : Rat := ((-45226833 : Rat) / 1243407332)
def q11EdgeS005G031082TAtanDown : Rat := ((-39992870793 : Rat) / 1099511627776)
def q11EdgeS005G031082TAtanUp : Rat := ((-4999108849 : Rat) / 137438953472)
def q11EdgeS005G031082TAtanIndex : Nat := 1
theorem q11EdgeS005G031082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G031082T = q11EdgeS005G031082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G031082T = N3.frac (295226833) (62500000) := by simp only [q11LiteralS005G031082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (62500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 62500000 ≤ (295226833 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G031082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082TAtanMagnitude = N3.frac (295226833) (62500000) := by simp only [q11EdgeS005G031082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (295226833 : Int) * 62500000 = (295226833 : Int) * 62500000 := by decide +kernel
  have hBridge11 : q11LiteralS005G031082T = q11EdgeS005G031082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G031082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082TAtanMagnitude = q11EdgeS005G031082TAtanReduced := by
  have hBridge1 : q11EdgeS005G031082TAtanMagnitude = N3.frac (295226833) (62500000) := by simp only [q11EdgeS005G031082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G031082TAtanReduced = N3.frac (62500000) (295226833) := by simp only [q11EdgeS005G031082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (62500000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 62500000 < (295226833 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G031082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 62500000 * (295226833 : Int) = (62500000 : Int) * 1 * (295226833 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G031082TAtanMagnitude) = N3.frac (62500000) (295226833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G031082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G031082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G031082TAtanMagnitude) = N3.frac (62500000) (295226833) := hBridge14.trans hBridge13
  have hInt16 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62500000 : Int) * 295226833 = (62500000 : Int) * 295226833 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G031082TAtanMagnitude) = q11EdgeS005G031082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G031082TAtanIndex_exact : atIdx q11EdgeS005G031082TAtanReduced = q11EdgeS005G031082TAtanIndex := by
  have hBridge1 : q11EdgeS005G031082TAtanReduced = N3.frac (62500000) (295226833) := by simp only [q11EdgeS005G031082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (295226833 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 295226833 ≤ (62500000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (295226833 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (62500000 : Int) * 8 < (3 : Int) * 295226833 := by decide +kernel
  have hBridge33 : q11EdgeS005G031082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G031082TAtanIndex]
theorem q11EdgeS005G031082TAtanRatio_exact : (q11EdgeS005G031082TAtanReduced - (q11EdgeS005G031082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082TAtanReduced * ((q11EdgeS005G031082TAtanIndex : Rat) / 4)) = q11EdgeS005G031082TAtanRatio := by
  have hBridge1 : q11EdgeS005G031082TAtanReduced = N3.frac (62500000) (295226833) := by simp only [q11EdgeS005G031082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G031082TAtanRatio = N3.frac (-45226833) (1243407332) := by simp only [q11EdgeS005G031082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G031082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G031082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1180907332 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((62500000 : Int) * 4 - (1 : Int) * 295226833) * (1180907332 : Int) = (-45226833 : Int) * 295226833 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G031082TAtanReduced - ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-45226833) (1180907332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (62500000 : Int) * (1 : Int) * (295226833 : Int) = (15625000 : Int) * 295226833 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082TAtanReduced * ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (15625000) (295226833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 295226833 + (15625000 : Int) * 1) * (295226833 : Int) = (310851833 : Int) * 1 * 295226833 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G031082TAtanReduced * ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (310851833) (295226833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1180907332 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (295226833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1243407332 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (310851833 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-45226833 : Int) * 295226833 * (1243407332 : Int) = (-45226833 : Int) * 1180907332 * (310851833 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G031082TAtanReduced - ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082TAtanReduced * ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-45226833) (1243407332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1243407332 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1243407332 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-45226833 : Int) * 1243407332 = (-45226833 : Int) * 1243407332 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082TAtanReduced - ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082TAtanReduced * ((q11EdgeS005G031082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082TAtanDown_exact : rdn q11EdgeS005G031082TAtanRatio = q11EdgeS005G031082TAtanDown := by
  have hBridge1 : q11EdgeS005G031082TAtanRatio = N3.frac (-45226833) (1243407332) := by simp only [q11EdgeS005G031082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1243407332 : Nat) := by decide +kernel
  have hInt3 : (-39992870793 : Int) * 1243407332 ≤ (-45226833 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-45226833 : Int) * 1099511627776 < ((-39992870793 : Int)+1) * 1243407332 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G031082TAtanRatio * (1099511627776 : Rat)⌋ = (-39992870793 : Int) := N3.floor_mul (-39992870793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G031082TAtanRatio) = N3.frac (-39992870793) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-39992870793 : Int) * 1099511627776 = (-39992870793 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G031082TAtanRatio) = q11EdgeS005G031082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G031082TAtanUp_exact : rup q11EdgeS005G031082TAtanRatio = q11EdgeS005G031082TAtanUp := by
  have hBridge1 : q11EdgeS005G031082TAtanRatio = N3.frac (-45226833) (1243407332) := by simp only [q11EdgeS005G031082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G031082TAtanRatio) = N3.frac (45226833) (1243407332) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-45226833) (1243407332))
  have hInt3 : 0 < (1243407332 : Nat) := by decide +kernel
  have hInt4 : (39992870792 : Int) * 1243407332 ≤ (45226833 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (45226833 : Int) * 1099511627776 < ((39992870792 : Int)+1) * 1243407332 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G031082TAtanRatio) * (1099511627776 : Rat)⌋ = (39992870792 : Int) := N3.floor_mul (39992870792 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G031082TAtanRatio) = N3.frac (-39992870792) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082TAtanUp = N3.frac (-4999108849) (137438953472) := by simp only [q11EdgeS005G031082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-39992870792 : Int) * 137438953472 = (-4999108849 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G031082TAtanRatio) = q11EdgeS005G031082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G031082TAtanH0 : Rat := ((993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G031082TAtanH1 : Rat := ((821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G031082TAtanH2 : Rat := ((135918789838138952465375560840584132109806080339473984872636922834421657357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G031082TAtanH3 : Rat := ((16059992965131801751409924992123894395108350375271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G031082TAtanH4 : Rat := ((13283789148332530589728295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082TAtanP1 : Rat := ((1599429714265592448849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082TAtanP2 : Rat := ((2558175410875714705076770747257608681424801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082TAtanP3 : Rat := ((4091621766458208932246311600434222692964302516684288796032504049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082TAtanP4 : Rat := ((6544261432809131750172470420371174498027445803240028805677106226938118611775417889601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082TAtanP5 : Rat := ((10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082TAtanP6 : Rat := ((16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082TAtanH6_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 6 0 = q11EdgeS005G031082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G031082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G031082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G031082TAtanH5_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 5 1 = q11EdgeS005G031082TAtanH5 := by
  have hBridge1 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (-1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-1599429714265592448849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH6)) = q11EdgeS005G031082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 5 0 q11EdgeS005G031082TAtanH6 q11EdgeS005G031082TAtanH5
    q11EdgeS005G031082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1b5d876e1e63e28e : q11EdgeS005G031082TAtanH4 = N3.frac (13283789148332530589728295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanH4_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 4 2 = q11EdgeS005G031082TAtanH4 := by
  have hBridge1 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (-1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1599429714265592448849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1599429714265592448849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH5) = N3.frac (-1599429714265592448849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1599429714265592448849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283789148332530589728295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH5)) = N3.frac (13283789148332530589728295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082TAtanH4 = N3.frac (13283789148332530589728295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b5d876e1e63e28e
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13283789148332530589728295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283789148332530589728295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH5)) = q11EdgeS005G031082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 4 1 q11EdgeS005G031082TAtanH5 q11EdgeS005G031082TAtanH4
    q11EdgeS005G031082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_296f2615c524de90 : q11EdgeS005G031082TAtanH3 = N3.frac (16059992965131801751409924992123894395108350375271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanH3_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 3 3 = q11EdgeS005G031082TAtanH3 := by
  have hBridge1 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (-1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082TAtanH4 = N3.frac (13283789148332530589728295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b5d876e1e63e28e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1599429714265592448849 : Int) * (13283789148332530589728295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2360720786875764118658309679316974443843942495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH4) = N3.frac (-2360720786875764118658309679316974443843942495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2360720786875764118658309679316974443843942495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059992965131801751409924992123894395108350375271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH4)) = N3.frac (16059992965131801751409924992123894395108350375271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082TAtanH3 = N3.frac (16059992965131801751409924992123894395108350375271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_296f2615c524de90
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16059992965131801751409924992123894395108350375271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059992965131801751409924992123894395108350375271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH4)) = q11EdgeS005G031082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 3 2 q11EdgeS005G031082TAtanH4 q11EdgeS005G031082TAtanH3
    q11EdgeS005G031082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_bbd935e4d0576054 : q11EdgeS005G031082TAtanH2 = N3.frac (135918789838138952465375560840584132109806080339473984872636922834421657357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanH2_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 2 4 = q11EdgeS005G031082TAtanH2 := by
  have hBridge1 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (-1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082TAtanH3 = N3.frac (16059992965131801751409924992123894395108350375271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_296f2615c524de90
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-1599429714265592448849 : Int) * (16059992965131801751409924992123894395108350375271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-25686829959328182507669343324118721782035943989734980545350933022013079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH3) = N3.frac (-25686829959328182507669343324118721782035943989734980545350933022013079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-25686829959328182507669343324118721782035943989734980545350933022013079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135918789838138952465375560840584132109806080339473984872636922834421657357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH3)) = N3.frac (135918789838138952465375560840584132109806080339473984872636922834421657357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082TAtanH2 = N3.frac (135918789838138952465375560840584132109806080339473984872636922834421657357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbd935e4d0576054
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135918789838138952465375560840584132109806080339473984872636922834421657357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135918789838138952465375560840584132109806080339473984872636922834421657357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH3)) = q11EdgeS005G031082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 2 3 q11EdgeS005G031082TAtanH3 q11EdgeS005G031082TAtanH2
    q11EdgeS005G031082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_45fb15654767be1d : q11EdgeS005G031082TAtanH1 = N3.frac (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanH1_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 1 5 = q11EdgeS005G031082TAtanH1 := by
  have hBridge1 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (-1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082TAtanH2 = N3.frac (135918789838138952465375560840584132109806080339473984872636922834421657357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbd935e4d0576054
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-1599429714265592448849 : Int) * (135918789838138952465375560840584132109806080339473984872636922834421657357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-217392551194139695271659128899859779099452884223480628379152928797751122489562400026086827032093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH2) = N3.frac (-217392551194139695271659128899859779099452884223480628379152928797751122489562400026086827032093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-217392551194139695271659128899859779099452884223480628379152928797751122489562400026086827032093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH2)) = N3.frac (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082TAtanH1 = N3.frac (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45fb15654767be1d
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH2)) = q11EdgeS005G031082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 1 4 q11EdgeS005G031082TAtanH2 q11EdgeS005G031082TAtanH1
    q11EdgeS005G031082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_bc645b8fbe1a4fc0 : q11EdgeS005G031082TAtanH0 = N3.frac (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanH0_exact : hsum (-q11EdgeS005G031082TAtanDown ^ 2) 0 6 = q11EdgeS005G031082TAtanH0 := by
  have hBridge1 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (-1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082TAtanH1 = N3.frac (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45fb15654767be1d
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-1599429714265592448849 : Int) * (821702831175967962636268379488577984784742882454640874544473560225161341058077924558762142989485481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-438085308159668929770223724622398535080837976417217065409776084248869766517370705554824771757442994413224993519106887123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH1) = N3.frac (-438085308159668929770223724622398535080837976417217065409776084248869766517370705554824771757442994413224993519106887123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-438085308159668929770223724622398535080837976417217065409776084248869766517370705554824771757442994413224993519106887123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH1)) = N3.frac (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082TAtanH0 = N3.frac (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc645b8fbe1a4fc0
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G031082TAtanDown ^ 2)) * q11EdgeS005G031082TAtanH1)) = q11EdgeS005G031082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G031082TAtanDown ^ 2) 0 5 q11EdgeS005G031082TAtanH1 q11EdgeS005G031082TAtanH0
    q11EdgeS005G031082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G031082TAtanP0_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G031082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_6eaae4c18b73b560 : q11EdgeS005G031082TAtanP1 = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanP1_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082TAtanP1 := by
  have hBridge1 : q11EdgeS005G031082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge9 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (1599429714265592448849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G031082TAtanP0 * (q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G031082TAtanP1 = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eaae4c18b73b560
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1599429714265592448849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1599429714265592448849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082TAtanP0 * (q11EdgeS005G031082TAtanDown ^ 2)) = q11EdgeS005G031082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082TAtanDown ^ 2) 0 q11EdgeS005G031082TAtanP0 q11EdgeS005G031082TAtanP1 q11EdgeS005G031082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_c642e290aa2e328d : q11EdgeS005G031082TAtanP2 = N3.frac (2558175410875714705076770747257608681424801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanP2_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082TAtanP2 := by
  have hBridge1 : q11EdgeS005G031082TAtanP1 = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eaae4c18b73b560
  have hBridge2 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge9 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1599429714265592448849 : Int) * (1599429714265592448849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2558175410875714705076770747257608681424801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G031082TAtanP1 * (q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (2558175410875714705076770747257608681424801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G031082TAtanP2 = N3.frac (2558175410875714705076770747257608681424801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c642e290aa2e328d
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2558175410875714705076770747257608681424801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2558175410875714705076770747257608681424801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082TAtanP1 * (q11EdgeS005G031082TAtanDown ^ 2)) = q11EdgeS005G031082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082TAtanDown ^ 2) 1 q11EdgeS005G031082TAtanP1 q11EdgeS005G031082TAtanP2 q11EdgeS005G031082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb5a7451c988fb2a : q11EdgeS005G031082TAtanP3 = N3.frac (4091621766458208932246311600434222692964302516684288796032504049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanP3_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082TAtanP3 := by
  have hBridge1 : q11EdgeS005G031082TAtanP2 = N3.frac (2558175410875714705076770747257608681424801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c642e290aa2e328d
  have hBridge2 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge9 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2558175410875714705076770747257608681424801 : Int) * (1599429714265592448849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4091621766458208932246311600434222692964302516684288796032504049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G031082TAtanP2 * (q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (4091621766458208932246311600434222692964302516684288796032504049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G031082TAtanP3 = N3.frac (4091621766458208932246311600434222692964302516684288796032504049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb5a7451c988fb2a
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4091621766458208932246311600434222692964302516684288796032504049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4091621766458208932246311600434222692964302516684288796032504049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082TAtanP2 * (q11EdgeS005G031082TAtanDown ^ 2)) = q11EdgeS005G031082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082TAtanDown ^ 2) 2 q11EdgeS005G031082TAtanP2 q11EdgeS005G031082TAtanP3 q11EdgeS005G031082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_078560c541b6a63f : q11EdgeS005G031082TAtanP4 = N3.frac (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanP4_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082TAtanP4 := by
  have hBridge1 : q11EdgeS005G031082TAtanP3 = N3.frac (4091621766458208932246311600434222692964302516684288796032504049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb5a7451c988fb2a
  have hBridge2 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge9 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4091621766458208932246311600434222692964302516684288796032504049 : Int) * (1599429714265592448849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G031082TAtanP3 * (q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G031082TAtanP4 = N3.frac (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_078560c541b6a63f
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082TAtanP3 * (q11EdgeS005G031082TAtanDown ^ 2)) = q11EdgeS005G031082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082TAtanDown ^ 2) 3 q11EdgeS005G031082TAtanP3 q11EdgeS005G031082TAtanP4 q11EdgeS005G031082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_db5e5c5381045627 : q11EdgeS005G031082TAtanP5 = N3.frac (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanP5_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082TAtanP5 := by
  have hBridge1 : q11EdgeS005G031082TAtanP4 = N3.frac (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_078560c541b6a63f
  have hBridge2 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge9 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6544261432809131750172470420371174498027445803240028805677106226938118611775417889601 : Int) * (1599429714265592448849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G031082TAtanP4 * (q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G031082TAtanP5 = N3.frac (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db5e5c5381045627
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082TAtanP4 * (q11EdgeS005G031082TAtanDown ^ 2)) = q11EdgeS005G031082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082TAtanDown ^ 2) 4 q11EdgeS005G031082TAtanP4 q11EdgeS005G031082TAtanP5 q11EdgeS005G031082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc3b8aca2cb038c0 : q11EdgeS005G031082TAtanP6 = N3.frac (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanP6_exact : (q11EdgeS005G031082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082TAtanP6 := by
  have hBridge1 : q11EdgeS005G031082TAtanP5 = N3.frac (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db5e5c5381045627
  have hBridge2 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-39992870793 : Int) * (-39992870793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1599429714265592448849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G031082TAtanDown ^ 2) = (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanDown) := pow_two q11EdgeS005G031082TAtanDown
  have hBridge9 : (q11EdgeS005G031082TAtanDown ^ 2) = N3.frac (1599429714265592448849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (10467086193557246231614516589865511098274527895688107196911042657940337543318435320681268569033453121519249 : Int) * (1599429714265592448849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G031082TAtanP5 * (q11EdgeS005G031082TAtanDown ^ 2)) = N3.frac (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G031082TAtanP6 = N3.frac (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cc3b8aca2cb038c0
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082TAtanP5 * (q11EdgeS005G031082TAtanDown ^ 2)) = q11EdgeS005G031082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082TAtanDown ^ 2) 5 q11EdgeS005G031082TAtanP5 q11EdgeS005G031082TAtanP6 q11EdgeS005G031082TAtanP5_exact hBridge19
def q11EdgeS005G031082TAtanSeries : QI := ⟨((-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913 : Rat) / (5005 * 2 ^ 520)), ((-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G031082TAtanShifted : QI := ⟨((341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711 : Rat) / (477313995361328125 * 2 ^ 520)), ((341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G031082TAtanPositive : QI := ⟨((2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G031082TAtanValue : QI := ⟨((1497727185207 : Rat) / 1099511627776), ((1497727185209 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4bc48ed5cc530cc8 : q11EdgeS005G031082TAtanSeries.lo = N3.frac (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_80a9a42c3c78a81d : q11EdgeS005G031082TAtanSeries.hi = N3.frac (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G031082TAtanSeries_exact : atser q11EdgeS005G031082TAtanRatio = q11EdgeS005G031082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G031082TAtanRatio q11EdgeS005G031082TAtanDown q11EdgeS005G031082TAtanUp q11EdgeS005G031082TAtanH0 q11EdgeS005G031082TAtanP6 q11EdgeS005G031082TAtanSeries
    q11EdgeS005G031082TAtanDown_exact q11EdgeS005G031082TAtanUp_exact q11EdgeS005G031082TAtanH0_exact q11EdgeS005G031082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G031082TAtanSeries.lo = N3.frac (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bc48ed5cc530cc8
      have hBridge3 : q11EdgeS005G031082TAtanSeries.hi = N3.frac (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80a9a42c3c78a81d
      have hBridge4 : q11EdgeS005G031082TAtanDown = N3.frac (-39992870793) (1099511627776) := by simp only [q11EdgeS005G031082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G031082TAtanUp = N3.frac (-4999108849) (137438953472) := by simp only [q11EdgeS005G031082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G031082TAtanH0 = N3.frac (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc645b8fbe1a4fc0
      have hBridge7 : q11EdgeS005G031082TAtanP6 = N3.frac (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cc3b8aca2cb038c0
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-39992870793 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G031082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G031082TAtanDown) = N3.frac (39992870793) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39992870793) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt16 : (-39992870793 : Int) * (993728117755300138087758657496537173081855892262833835374394076183900464709966489226858636241095622108409496215988678062637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-39742040216758807613478790084226152007984140311913241974156775069487329791918346023009583904466324411739575220900257622509915101861141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanH0) = N3.frac (-39742040216758807613478790084226152007984140311913241974156775069487329791918346023009583904466324411739575220900257622509915101861141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (39992870793 : Int) * (16741368679754594037319211060700226218456771713843170489451937860184538773905543718552335527153119916837388497111726521201394401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) = N3.frac (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt36 : ((-39742040216758807613478790084226152007984140311913241974156775069487329791918346023009583904466324411739575220900257622509915101861141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanH0) - (((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt41 : ((-39742040216758807613478790084226152007984140311913241974156775069487329791918346023009583904466324411739575220900257622509915101861141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (669535394507402474282675428047280627260612663007627086850121920225825158321103049922476311745818267960912583356533732447558741410626629993 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-624587321048635052931236120103272605404452345911470037052068759561556145020800903088211060342787363861410510925377562737824139710891973292890921469401299841303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanH0) + (((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-624587321048635052931236120103272605404452345911470037052068759561556145020800903088211060342787363861410510925377562737824139710891973292890921469401299841303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-4999108849 : Int) * 1099511627776 - (-39992870793 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G031082TAtanUp - q11EdgeS005G031082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt51 : ((-624587321048635052931236120103272605404452345911470037052068759561556145020800903088211060342787363861410510925377562737824139710891973292890921469401299841303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanH0) + (((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G031082TAtanUp - q11EdgeS005G031082TAtanDown)) = N3.frac (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt55 : (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanH0) - (((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G031082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt59 : (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G031082TAtanDown * q11EdgeS005G031082TAtanH0) + (((-q11EdgeS005G031082TAtanDown) * q11EdgeS005G031082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G031082TAtanUp - q11EdgeS005G031082TAtanDown)) = q11EdgeS005G031082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_d523942404d857be : q11EdgeS005G031082TAtanShifted.lo = N3.frac (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_a0975b397d75406d : q11EdgeS005G031082TAtanShifted.hi = N3.frac (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G031082TAtanShifted_exact : atanS q11EdgeS005G031082TAtanReduced = q11EdgeS005G031082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G031082TAtanReduced q11EdgeS005G031082TAtanRatio q11EdgeS005G031082TAtanIndex q11EdgeS005G031082TAtanSeries q11EdgeS005G031082TAtanShifted
    q11EdgeS005G031082TAtanIndex_exact q11EdgeS005G031082TAtanRatio_exact q11EdgeS005G031082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G031082TAtanShifted.lo = N3.frac (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d523942404d857be
      have hBridge3 : q11EdgeS005G031082TAtanShifted.hi = N3.frac (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0975b397d75406d
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (244978663126864154172 : Rat) = N3.frac (244978663126864154172) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154172 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (244978663126864154172 : Int) * 1 * (250000000000000000000 : Int) = (61244665781716038543 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((244978663126864154172 : Rat) / ((10 : Rat)^21)) = N3.frac (61244665781716038543) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (244978663126864154174 : Rat) = N3.frac (244978663126864154174) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154174 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (244978663126864154174 : Int) * 1 * (500000000000000000000 : Int) = (122489331563432077087 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((244978663126864154174 : Rat) / ((10 : Rat)^21)) = N3.frac (122489331563432077087) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G031082TAtanSeries.lo = N3.frac (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bc48ed5cc530cc8
      have hBridge23 : q11EdgeS005G031082TAtanSeries.hi = N3.frac (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80a9a42c3c78a81d
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((61244665781716038543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-624587321048635053446778373873972510602112425507876120042740510077429001895394781662096432250036712301717270969657629067726828895422947277511152355583804935913 : Int) * 250000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711 : Int) * 250000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G031082TAtanSeries.lo) = N3.frac (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((122489331563432077087 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-624587321033010701436904578985207711269337548551198303348030578951506064437875917535418133414085231815577733609722628947561499563300256174616083601443317510423 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G031082TAtanSeries.hi) = N3.frac (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G031082TAtanSeries.lo) = q11EdgeS005G031082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G031082TAtanSeries.hi) = q11EdgeS005G031082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G031082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_c32371620c1890c0 : q11EdgeS005G031082TAtanPositive.lo = N3.frac (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7194a3f4285cdbd9 : q11EdgeS005G031082TAtanPositive.hi = N3.frac (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082TAtanPositive_exact : atanP q11EdgeS005G031082TAtanMagnitude = q11EdgeS005G031082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082TAtanMagnitude q11EdgeS005G031082TAtanReduced q11EdgeS005G031082TAtanShifted q11EdgeS005G031082TAtanPositive q11EdgeS005G031082TAtanReduced_exact q11EdgeS005G031082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G031082TAtanMagnitude = N3.frac (295226833) (62500000) := by simp only [q11EdgeS005G031082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082TAtanShifted.lo = N3.frac (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d523942404d857be
  have hBridge3 : q11EdgeS005G031082TAtanShifted.hi = N3.frac (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0975b397d75406d
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (62500000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 62500000 < (295226833 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (341791094292505470139150290601828096396821400714231339372877776518821580249967804561387074483757917914977489741583616223231021522516260168487429095712824568074651705514205337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082TAtanShifted.hi) = N3.frac (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (341791094291015415813642925644236228858725994138448545398273794089017714718853402387400454298968570359148160407186721752269765746050171606726444264467490970150234876252708711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082TAtanShifted.lo) = N3.frac (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082TAtanPositive.lo = N3.frac (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c32371620c1890c0
  have hBridge46 : q11EdgeS005G031082TAtanPositive.hi = N3.frac (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7194a3f4285cdbd9
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082TAtanShifted.hi) = q11EdgeS005G031082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082TAtanShifted.lo) = q11EdgeS005G031082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082TAtanValue_exact : atanI q11LiteralS005G031082T = q11EdgeS005G031082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G031082T q11EdgeS005G031082TAtanMagnitude q11EdgeS005G031082TAtanPositive q11EdgeS005G031082TAtanValue q11EdgeS005G031082TAtanMagnitude_exact q11EdgeS005G031082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G031082T = N3.frac (295226833) (62500000) := by simp only [q11LiteralS005G031082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082TAtanPositive.lo = N3.frac (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c32371620c1890c0
  have hBridge3 : q11EdgeS005G031082TAtanPositive.hi = N3.frac (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7194a3f4285cdbd9
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (62500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 62500000 ≤ (295226833 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G031082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (1497727185207 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175126268052144482946494661524516048944511229470889605779168794164836460295676467044126471849820372077246587965581148179756763323280066516367389329699409430328577462766665728 rfl
  have hInt11 : (2231694792203105299857846223605438398817560023055982722614653593111469214659443490172902475260674010027986602035955616489016669084120639321190767790799947003423672709168684903 : Int) * 1099511627776 < ((1497727185207 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1463205731199874522995106781737697326739918114573664321357218535567278504804863147674950209359294658576772197440262667360356473577935572706823538728783278569671422537233334271 rfl
  have hBridge12 : (rdn q11EdgeS005G031082TAtanPositive.lo) = N3.frac (1497727185207) 1099511627776 := root129_rdn_cert (1497727185207 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1497727185209 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175126334720223495278707862520054940574891671313538835848970410433049261161177611451761953794337729108333365579783697939264185864322516787677458706630011779257458715938258943 rfl
  have hInt15 : (2231694792204595354191545248559290361385363436848076583467679722261495849826239828995549670270966055657411314776398086113248018787615946960652318806551358797464044178722594969 : Int) * 1099511627776 ≤ (1497727185209 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1463205664531795510662893580742158435109537672731015091287416919299065703939362003267314727414777301545685419826060117600849051036893122435513469351852676220742541284061741056 rfl
  have hBridge16 : (rup q11EdgeS005G031082TAtanPositive.hi) = N3.frac (1497727185209) 1099511627776 := root129_rup_cert (1497727185209 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G031082TAtanValue.lo = N3.frac (1497727185207) (1099511627776) := by simp only [q11EdgeS005G031082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G031082TAtanValue.hi = N3.frac (1497727185209) (1099511627776) := by simp only [q11EdgeS005G031082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1497727185207 : Int) * 1099511627776 = (1497727185207 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G031082TAtanPositive.lo) = q11EdgeS005G031082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1497727185209 : Int) * 1099511627776 = (1497727185209 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G031082TAtanPositive.hi) = q11EdgeS005G031082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G031082T : QI := ⟨((1497727185207 : Rat) / 549755813888), ((1497727185209 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082T_exact : smul 2 (atanI q11LiteralS005G031082T) = q11EdgeS005G031082T := by
  exact q11TFromAtan082_exact q11LiteralS005G031082T q11EdgeS005G031082TAtanValue q11EdgeS005G031082T q11EdgeS005G031082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G031082TAtanValue.lo = N3.frac (1497727185207) (1099511627776) := by simp only [q11EdgeS005G031082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G031082TAtanValue.hi = N3.frac (1497727185209) (1099511627776) := by simp only [q11EdgeS005G031082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G031082T.lo = N3.frac (1497727185207) (549755813888) := by simp only [q11EdgeS005G031082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G031082T.hi = N3.frac (1497727185209) (549755813888) := by simp only [q11EdgeS005G031082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1497727185207 : Int) * (549755813888 : Int) = (1497727185207 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G031082TAtanValue.lo) = N3.frac (1497727185207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1497727185207 : Int) * 549755813888 = (1497727185207 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G031082TAtanValue.lo) = q11EdgeS005G031082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1497727185209 : Int) * (549755813888 : Int) = (1497727185209 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G031082TAtanValue.hi) = N3.frac (1497727185209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1497727185209 : Int) * 549755813888 = (1497727185209 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G031082TAtanValue.hi) = q11EdgeS005G031082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
