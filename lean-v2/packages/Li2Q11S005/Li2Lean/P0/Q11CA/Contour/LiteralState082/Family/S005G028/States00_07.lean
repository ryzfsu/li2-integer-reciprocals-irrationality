/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.LiteralCoordinates
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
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

def q11LiteralS005G028082FS00 : FS := ⟨((1 : Rat) / 1), ((-2722761778547554161 : Rat) / 3222761778547554161), ((0 : Rat) / 1), ((1724169881000000000 : Rat) / 3222761778547554161), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G028082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 0 = q11LiteralS005G028082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S q11LiteralS005G028082FS00 ?_
  have hBridge1 : q11LiteralS005G028082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS00.c1 = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS00.s1 = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G028082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-2722761778547554161 : Int) * 3222761778547554161 = (-2722761778547554161 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge21 : q11LiteralS005G028082C = q11LiteralS005G028082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G028082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1724169881000000000 : Int) * 3222761778547554161 = (1724169881000000000 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge29 : q11LiteralS005G028082S = q11LiteralS005G028082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G028082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G028082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G028082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G028082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G028082FS01 : FS := ⟨((-2722761778547554161 : Rat) / 3222761778547554161), ((4440669924171886205211132075228413921 : Rat) / 10386193481266994527211132075228413921), ((1724169881000000000 : Rat) / 3222761778547554161), ((-9389007703419369621224849682000000000 : Rat) / 10386193481266994527211132075228413921), ⟨((-397794398705 : Rat) / 1099511627776), ((-397794398703 : Rat) / 1099511627776)⟩, ⟨((31487565607 : Rat) / 137438953472), ((125950262429 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G028082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 1 = q11LiteralS005G028082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 0 q11LiteralS005G028082FS00 q11LiteralS005G028082FS01
    q11LiteralS005G028082FS00_exact ?_
  have hBridge1 : q11LiteralS005G028082FS01.c0 = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS01.c1 = N3.frac (4440669924171886205211132075228413921) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS01.s0 = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS01.s1 = N3.frac (-9389007703419369621224849682000000000) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS01.v.lo = N3.frac (-397794398705) (1099511627776) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS01.v.hi = N3.frac (-397794398703) (1099511627776) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS01.d.lo = N3.frac (31487565607) (137438953472) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS01.d.hi = N3.frac (125950262429) (549755813888) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS00.c1 = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS00.s1 = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G028082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (-2722761778547554161 : Int) * (10386193481266994527211132075228413921 : Int) = (14826863405438880732422264150456827842 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS00.c1) = N3.frac (14826863405438880732422264150456827842) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((14826863405438880732422264150456827842 : Int) * 1 - (1 : Int) * 10386193481266994527211132075228413921) * (10386193481266994527211132075228413921 : Int) = (4440669924171886205211132075228413921 : Int) * 10386193481266994527211132075228413921 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS00.c1) - q11LiteralS005G028082FS00.c0) = N3.frac (4440669924171886205211132075228413921) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (1724169881000000000 : Int) * (10386193481266994527211132075228413921 : Int) = (-9389007703419369621224849682000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS00.s1) = N3.frac (-9389007703419369621224849682000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9389007703419369621224849682000000000 : Int) * 1 - (0 : Int) * 10386193481266994527211132075228413921) * (10386193481266994527211132075228413921 : Int) = (-9389007703419369621224849682000000000 : Int) * 10386193481266994527211132075228413921 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS00.s1) - q11LiteralS005G028082FS00.s0) = N3.frac (-9389007703419369621224849682000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (1724169881000000000 : Int) * (3222761778547554161 : Int) = (1724169881000000000 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) = N3.frac (1724169881000000000) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-2722761778547554161 : Int) * 1 < (0 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge70 : q11LiteralS005G028082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-2722761778547554161 : Int) * (470844197229 : Int) * (3543464049065098112584631975936 : Int) = (-1281996583866027412537443619869 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-1281996583866027412537443619869) (3543464049065098112584631975936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 3543464049065098112584631975936 + (-1281996583866027412537443619869 : Int) * 1) * (3543464049065098112584631975936 : Int) = (-1281996583866027412537443619869 : Int) * 1 * 3543464049065098112584631975936 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS00.v.lo + (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-1281996583866027412537443619869) (3543464049065098112584631975936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-2722761778547554161 : Int) * (470844197227 : Int) * (3543464049065098112584631975936 : Int) = (-1281996583860581888980348511547 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-1281996583860581888980348511547) (3543464049065098112584631975936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 3543464049065098112584631975936 + (-1281996583860581888980348511547 : Int) * 1) * (3543464049065098112584631975936 : Int) = (-1281996583860581888980348511547 : Int) * 1 * 3543464049065098112584631975936 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS00.v.hi + (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-1281996583860581888980348511547) (3543464049065098112584631975936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 3222761778547554161 ≤ (1724169881000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1724169881000000000 : Int) * (470844197227 : Int) * (6920828220830269751141859328 : Int) = (1585576920903158437474609375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (1585576920903158437474609375) (6920828220830269751141859328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 6920828220830269751141859328 + (1585576920903158437474609375 : Int) * 1) * (6920828220830269751141859328 : Int) = (1585576920903158437474609375 : Int) * 1 * 6920828220830269751141859328 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (1585576920903158437474609375) (6920828220830269751141859328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1724169881000000000 : Int) * (470844197229 : Int) * (6920828220830269751141859328 : Int) = (1585576920909893476072265625 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (1585576920909893476072265625) (6920828220830269751141859328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 6920828220830269751141859328 + (1585576920909893476072265625 : Int) * 1) * (6920828220830269751141859328 : Int) = (1585576920909893476072265625 : Int) * 1 * 6920828220830269751141859328 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (1585576920909893476072265625) (6920828220830269751141859328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3543464049065098112584631975936 : Nat) := by decide +kernel
  have hInt116 : (-397794398705 : Int) * 3543464049065098112584631975936 ≤ (-1281996583866027412537443619869 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1281996583866027412537443619869 : Int) * 1099511627776 < ((-397794398705 : Int) + 1) * 3543464049065098112584631975936 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS00.v.lo + (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-397794398705) 1099511627776 := root129_rdn_cert (-397794398705 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (3543464049065098112584631975936 : Nat) := by decide +kernel
  have hInt120 : ((-397794398703 : Int) - 1) * 3543464049065098112584631975936 < (-1281996583860581888980348511547 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1281996583860581888980348511547 : Int) * 1099511627776 ≤ (-397794398703 : Int) * 3543464049065098112584631975936 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS00.v.hi + (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-397794398703) 1099511627776 := root129_rup_cert (-397794398703 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (6920828220830269751141859328 : Nat) := by decide +kernel
  have hInt124 : (251900524856 : Int) * 6920828220830269751141859328 ≤ (1585576920903158437474609375 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1585576920903158437474609375 : Int) * 1099511627776 < ((251900524856 : Int) + 1) * 6920828220830269751141859328 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (251900524856) 1099511627776 := root129_rdn_cert (251900524856 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (6920828220830269751141859328 : Nat) := by decide +kernel
  have hInt128 : ((251900524858 : Int) - 1) * 6920828220830269751141859328 < (1585576920909893476072265625 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1585576920909893476072265625 : Int) * 1099511627776 ≤ (251900524858 : Int) * 6920828220830269751141859328 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (251900524858) 1099511627776 := root129_rup_cert (251900524858 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-2722761778547554161 : Int) * 3222761778547554161 = (-2722761778547554161 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS00.c1 = q11LiteralS005G028082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (4440669924171886205211132075228413921 : Int) * 10386193481266994527211132075228413921 = (4440669924171886205211132075228413921 : Int) * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS00.c1) - q11LiteralS005G028082FS00.c0) = q11LiteralS005G028082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1724169881000000000 : Int) * 3222761778547554161 = (1724169881000000000 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS00.s1 = q11LiteralS005G028082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-9389007703419369621224849682000000000 : Int) * 10386193481266994527211132075228413921 = (-9389007703419369621224849682000000000 : Int) * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS00.s1) - q11LiteralS005G028082FS00.s0) = q11LiteralS005G028082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-397794398705 : Int) * 1099511627776 = (-397794398705 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS00.v.lo + (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G028082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-397794398703 : Int) * 1099511627776 = (-397794398703 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS00.v.hi + (q11LiteralS005G028082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G028082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (251900524856 : Int) * 137438953472 = (31487565607 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G028082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (251900524858 : Int) * 549755813888 = (125950262429 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G028082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G028082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G028082FS02 : FS := ⟨((4440669924171886205211132075228413921 : Rat) / 10386193481266994527211132075228413921), ((4097357954031780456600058545033226547026205394126124719 : Rat) / 33472227376027032432850035793494636097473794605873875281), ((-9389007703419369621224849682000000000 : Rat) / 10386193481266994527211132075228413921), ((33220500648078529807178107192065572433967940203000000000 : Rat) / 33472227376027032432850035793494636097473794605873875281), ⟨((-326254367979 : Rat) / 1099511627776), ((-40781795997 : Rat) / 137438953472)⟩, ⟨((-25308424001 : Rat) / 549755813888), ((-25308423999 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G028082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 2 = q11LiteralS005G028082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 1 q11LiteralS005G028082FS01 q11LiteralS005G028082FS02
    q11LiteralS005G028082FS01_exact ?_
  have hBridge1 : q11LiteralS005G028082FS02.c0 = N3.frac (4440669924171886205211132075228413921) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS02.c1 = N3.frac (4097357954031780456600058545033226547026205394126124719) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS02.s0 = N3.frac (-9389007703419369621224849682000000000) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS02.s1 = N3.frac (33220500648078529807178107192065572433967940203000000000) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS02.v.lo = N3.frac (-326254367979) (1099511627776) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS02.v.hi = N3.frac (-40781795997) (137438953472) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS02.d.lo = N3.frac (-25308424001) (549755813888) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS02.d.hi = N3.frac (-25308423999) (549755813888) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS01.c0 = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS01.c1 = N3.frac (4440669924171886205211132075228413921) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS01.s0 = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS01.s1 = N3.frac (-9389007703419369621224849682000000000) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS01.v.lo = N3.frac (-397794398705) (1099511627776) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS01.v.hi = N3.frac (-397794398703) (1099511627776) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS01.d.lo = N3.frac (31487565607) (137438953472) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS01.d.hi = N3.frac (125950262429) (549755813888) := by simp only [q11LiteralS005G028082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (4440669924171886205211132075228413921 : Int) * (33472227376027032432850035793494636097473794605873875281 : Int) = (-24181772681361754712644411210847202589947589211747750562 : Int) * 3222761778547554161 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS01.c1) = N3.frac (-24181772681361754712644411210847202589947589211747750562) (33472227376027032432850035793494636097473794605873875281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-24181772681361754712644411210847202589947589211747750562 : Int) * 3222761778547554161 - (-2722761778547554161 : Int) * 33472227376027032432850035793494636097473794605873875281) * (33472227376027032432850035793494636097473794605873875281 : Int) = (4097357954031780456600058545033226547026205394126124719 : Int) * 33472227376027032432850035793494636097473794605873875281 * 3222761778547554161 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS01.c1) - q11LiteralS005G028082FS01.c0) = N3.frac (4097357954031780456600058545033226547026205394126124719) (33472227376027032432850035793494636097473794605873875281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (-9389007703419369621224849682000000000 : Int) * (33472227376027032432850035793494636097473794605873875281 : Int) = (51128062626717619490387376044087429911957253604000000000 : Int) * 3222761778547554161 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS01.s1) = N3.frac (51128062626717619490387376044087429911957253604000000000) (33472227376027032432850035793494636097473794605873875281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((51128062626717619490387376044087429911957253604000000000 : Int) * 3222761778547554161 - (1724169881000000000 : Int) * 33472227376027032432850035793494636097473794605873875281) * (33472227376027032432850035793494636097473794605873875281 : Int) = (33220500648078529807178107192065572433967940203000000000 : Int) * 33472227376027032432850035793494636097473794605873875281 * 3222761778547554161 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS01.s1) - q11LiteralS005G028082FS01.s0) = N3.frac (33220500648078529807178107192065572433967940203000000000) (33472227376027032432850035793494636097473794605873875281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-9389007703419369621224849682000000000 : Int) * (10386193481266994527211132075228413921 : Int) = (-18778015406838739242449699364000000000 : Int) * 1 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) = N3.frac (-18778015406838739242449699364000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (10386193481266994527211132075228413921 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 10386193481266994527211132075228413921 ≤ (4440669924171886205211132075228413921 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G028082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1427467562623044164434649419207764784660676083712 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4440669924171886205211132075228413921 : Int) * (20915442193 : Int) * (1427467562623044164434649419207764784660676083712 : Int) = (92878575097210779320867568279528018635751968753 : Int) * 10386193481266994527211132075228413921 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (92878575097210779320867568279528018635751968753) (1427467562623044164434649419207764784660676083712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1427467562623044164434649419207764784660676083712 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11419740500984353315477195353662118277285408669696 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-397794398705 : Int) * 1427467562623044164434649419207764784660676083712 + (92878575097210779320867568279528018635751968753 : Int) * 1099511627776) * (11419740500984353315477195353662118277285408669696 : Int) = (-3388540989936708534947537498211601592149030622281 : Int) * 1099511627776 * 1427467562623044164434649419207764784660676083712 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS01.v.lo + (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-3388540989936708534947537498211601592149030622281) (11419740500984353315477195353662118277285408669696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (11419740500984353315477195353662118277285408669696 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (4440669924171886205211132075228413921 : Int) * (167323537545 : Int) * (11419740500984353315477195353662118277285408669696 : Int) = (743028600782126904491112432441435281161244163945 : Int) * 10386193481266994527211132075228413921 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (743028600782126904491112432441435281161244163945) (11419740500984353315477195353662118277285408669696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (11419740500984353315477195353662118277285408669696 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (5709870250492176657738597676831059138642704334848 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-397794398703 : Int) * 11419740500984353315477195353662118277285408669696 + (743028600782126904491112432441435281161244163945 : Int) * 1099511627776) * (5709870250492176657738597676831059138642704334848 : Int) = (-1694270494955747739030415811475984097961672690259 : Int) * 1099511627776 * 11419740500984353315477195353662118277285408669696 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS01.v.hi + (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-1694270494955747739030415811475984097961672690259) (5709870250492176657738597676831059138642704334848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (10386193481266994527211132075228413921 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-18778015406838739242449699364000000000 : Int) * 1 < (0 : Int) * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (5576045166496266267322849293780331190080765952 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-18778015406838739242449699364000000000 : Int) * (167323537545 : Int) * (5576045166496266267322849293780331190080765952 : Int) = (-1534181623997446404001219301419051084658203125 : Int) * 10386193481266994527211132075228413921 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-1534181623997446404001219301419051084658203125) (5576045166496266267322849293780331190080765952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (5576045166496266267322849293780331190080765952 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1427467562623044164434649419207764784660676083712 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((31487565607 : Int) * 5576045166496266267322849293780331190080765952 + (-1534181623997446404001219301419051084658203125 : Int) * 137438953472) * (1427467562623044164434649419207764784660676083712 : Int) = (-65714547094956063765041673203780334824460384953 : Int) * 137438953472 * 5576045166496266267322849293780331190080765952 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-65714547094956063765041673203780334824460384953) (1427467562623044164434649419207764784660676083712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (697005645812033283415356161722541398760095744 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-18778015406838739242449699364000000000 : Int) * (20915442193 : Int) * (697005645812033283415356161722541398760095744 : Int) = (-191772702998534681395731102909165461548828125 : Int) * 10386193481266994527211132075228413921 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-191772702998534681395731102909165461548828125) (697005645812033283415356161722541398760095744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (697005645812033283415356161722541398760095744 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (5709870250492176657738597676831059138642704334848 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((125950262429 : Int) * 697005645812033283415356161722541398760095744 + (-191772702998534681395731102909165461548828125 : Int) * 549755813888) * (5709870250492176657738597676831059138642704334848 : Int) = (-262858188360049053875480328666685357540613125891 : Int) * 549755813888 * 697005645812033283415356161722541398760095744 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-262858188360049053875480328666685357540613125891) (5709870250492176657738597676831059138642704334848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (11419740500984353315477195353662118277285408669696 : Nat) := by decide +kernel
  have hInt116 : (-326254367979 : Int) * 11419740500984353315477195353662118277285408669696 ≤ (-3388540989936708534947537498211601592149030622281 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-3388540989936708534947537498211601592149030622281 : Int) * 1099511627776 < ((-326254367979 : Int) + 1) * 11419740500984353315477195353662118277285408669696 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS01.v.lo + (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-326254367979) 1099511627776 := root129_rdn_cert (-326254367979 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (5709870250492176657738597676831059138642704334848 : Nat) := by decide +kernel
  have hInt120 : ((-326254367976 : Int) - 1) * 5709870250492176657738597676831059138642704334848 < (-1694270494955747739030415811475984097961672690259 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1694270494955747739030415811475984097961672690259 : Int) * 1099511627776 ≤ (-326254367976 : Int) * 5709870250492176657738597676831059138642704334848 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS01.v.hi + (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-326254367976) 1099511627776 := root129_rup_cert (-326254367976 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1427467562623044164434649419207764784660676083712 : Nat) := by decide +kernel
  have hInt124 : (-50616848002 : Int) * 1427467562623044164434649419207764784660676083712 ≤ (-65714547094956063765041673203780334824460384953 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-65714547094956063765041673203780334824460384953 : Int) * 1099511627776 < ((-50616848002 : Int) + 1) * 1427467562623044164434649419207764784660676083712 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-50616848002) 1099511627776 := root129_rdn_cert (-50616848002 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (5709870250492176657738597676831059138642704334848 : Nat) := by decide +kernel
  have hInt128 : ((-50616847998 : Int) - 1) * 5709870250492176657738597676831059138642704334848 < (-262858188360049053875480328666685357540613125891 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-262858188360049053875480328666685357540613125891 : Int) * 1099511627776 ≤ (-50616847998 : Int) * 5709870250492176657738597676831059138642704334848 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-50616847998) 1099511627776 := root129_rup_cert (-50616847998 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (4440669924171886205211132075228413921 : Int) * 10386193481266994527211132075228413921 = (4440669924171886205211132075228413921 : Int) * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS01.c1 = q11LiteralS005G028082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (4097357954031780456600058545033226547026205394126124719 : Int) * 33472227376027032432850035793494636097473794605873875281 = (4097357954031780456600058545033226547026205394126124719 : Int) * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS01.c1) - q11LiteralS005G028082FS01.c0) = q11LiteralS005G028082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-9389007703419369621224849682000000000 : Int) * 10386193481266994527211132075228413921 = (-9389007703419369621224849682000000000 : Int) * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS01.s1 = q11LiteralS005G028082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (33220500648078529807178107192065572433967940203000000000 : Int) * 33472227376027032432850035793494636097473794605873875281 = (33220500648078529807178107192065572433967940203000000000 : Int) * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS01.s1) - q11LiteralS005G028082FS01.s0) = q11LiteralS005G028082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-326254367979 : Int) * 1099511627776 = (-326254367979 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS01.v.lo + (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G028082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-326254367976 : Int) * 137438953472 = (-40781795997 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS01.v.hi + (q11LiteralS005G028082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G028082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-50616848002 : Int) * 549755813888 = (-25308424001 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G028082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-50616847998 : Int) * 549755813888 = (-25308423999 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G028082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G028082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G028082FS03 : FS := ⟨((4097357954031780456600058545033226547026205394126124719 : Rat) / 33472227376027032432850035793494636097473794605873875281), ((-68433916279423519837651805377377545119105804508205524878748594930693405759 : Rat) / 107873015030313010997037160218295404450684552338785477369251405069306594241), ((33220500648078529807178107192065572433967940203000000000 : Rat) / 33472227376027032432850035793494636097473794605873875281), ((-83386968252785095081702607345442974397385653374912005777002446244000000000 : Rat) / 107873015030313010997037160218295404450684552338785477369251405069306594241), ⟨((-318353224683 : Rat) / 1099511627776), ((-318353224679 : Rat) / 1099511627776)⟩, ⟨((141565484325 : Rat) / 1099511627776), ((141565484333 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G028082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 3 = q11LiteralS005G028082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 2 q11LiteralS005G028082FS02 q11LiteralS005G028082FS03
    q11LiteralS005G028082FS02_exact ?_
  have hBridge1 : q11LiteralS005G028082FS03.c0 = N3.frac (4097357954031780456600058545033226547026205394126124719) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS03.c1 = N3.frac (-68433916279423519837651805377377545119105804508205524878748594930693405759) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS03.s0 = N3.frac (33220500648078529807178107192065572433967940203000000000) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS03.s1 = N3.frac (-83386968252785095081702607345442974397385653374912005777002446244000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS03.v.lo = N3.frac (-318353224683) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS03.v.hi = N3.frac (-318353224679) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS03.d.lo = N3.frac (141565484325) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS03.d.hi = N3.frac (141565484333) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS02.c0 = N3.frac (4440669924171886205211132075228413921) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS02.c1 = N3.frac (4097357954031780456600058545033226547026205394126124719) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS02.s0 = N3.frac (-9389007703419369621224849682000000000) (10386193481266994527211132075228413921) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS02.s1 = N3.frac (33220500648078529807178107192065572433967940203000000000) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS02.v.lo = N3.frac (-326254367979) (1099511627776) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS02.v.hi = N3.frac (-40781795997) (137438953472) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS02.d.lo = N3.frac (-25308424001) (549755813888) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS02.d.hi = N3.frac (-25308423999) (549755813888) := by simp only [q11LiteralS005G028082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (4097357954031780456600058545033226547026205394126124719 : Int) * (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) = (-22312259260531076442709150708457205902868841381167798071497189861386811518 : Int) * 3222761778547554161 * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS02.c1) = N3.frac (-22312259260531076442709150708457205902868841381167798071497189861386811518) (107873015030313010997037160218295404450684552338785477369251405069306594241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-22312259260531076442709150708457205902868841381167798071497189861386811518 : Int) * 10386193481266994527211132075228413921 - (4440669924171886205211132075228413921 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241) * (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) = (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS02.c1) - q11LiteralS005G028082FS02.c0) = N3.frac (-68433916279423519837651805377377545119105804508205524878748594930693405759) (107873015030313010997037160218295404450684552338785477369251405069306594241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (33220500648078529807178107192065572433967940203000000000 : Int) * (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) = (-180903018857604946923553711903251891508035733666368008665503669366000000000 : Int) * 3222761778547554161 * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS02.s1) = N3.frac (-180903018857604946923553711903251891508035733666368008665503669366000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-180903018857604946923553711903251891508035733666368008665503669366000000000 : Int) * 10386193481266994527211132075228413921 - (-9389007703419369621224849682000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241) * (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) = (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS02.s1) - q11LiteralS005G028082FS02.s0) = N3.frac (-83386968252785095081702607345442974397385653374912005777002446244000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (33220500648078529807178107192065572433967940203000000000 : Int) * (33472227376027032432850035793494636097473794605873875281 : Int) = (99661501944235589421534321576196717301903820609000000000 : Int) * 1 * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) = N3.frac (99661501944235589421534321576196717301903820609000000000) (33472227376027032432850035793494636097473794605873875281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (33472227376027032432850035793494636097473794605873875281 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 33472227376027032432850035793494636097473794605873875281 ≤ (4097357954031780456600058545033226547026205394126124719 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G028082FS02.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (9200775801875967917505422067551287781764545027151968245291379851264 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4097357954031780456600058545033226547026205394126124719 : Int) * (16136548717 : Int) * (9200775801875967917505422067551287781764545027151968245291379851264 : Int) = (66117216236221271904175348896980798559786054817964397170561435523 : Int) * 33472227376027032432850035793494636097473794605873875281 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (66117216236221271904175348896980798559786054817964397170561435523) (9200775801875967917505422067551287781764545027151968245291379851264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (9200775801875967917505422067551287781764545027151968245291379851264 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (36803103207503871670021688270205151127058180108607872981165519405056 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-326254367979 : Int) * 9200775801875967917505422067551287781764545027151968245291379851264 + (66117216236221271904175348896980798559786054817964397170561435523 : Int) * 1099511627776) * (36803103207503871670021688270205151127058180108607872981165519405056 : Int) = (-10655991522470195954781721789906197065468767678382382992107880285007 : Int) * 1099511627776 * 9200775801875967917505422067551287781764545027151968245291379851264 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS02.v.lo + (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-10655991522470195954781721789906197065468767678382382992107880285007) (36803103207503871670021688270205151127058180108607872981165519405056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (36803103207503871670021688270205151127058180108607872981165519405056 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (4097357954031780456600058545033226547026205394126124719 : Int) * (64546194869 : Int) * (36803103207503871670021688270205151127058180108607872981165519405056 : Int) = (264468864948982445570733176044523252784177445818883794076371866811 : Int) * 33472227376027032432850035793494636097473794605873875281 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (264468864948982445570733176044523252784177445818883794076371866811) (36803103207503871670021688270205151127058180108607872981165519405056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (36803103207503871670021688270205151127058180108607872981165519405056 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (36803103207503871670021688270205151127058180108607872981165519405056 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-40781795997 : Int) * 36803103207503871670021688270205151127058180108607872981165519405056 + (264468864948982445570733176044523252784177445818883794076371866811 : Int) * 137438953472) * (36803103207503871670021688270205151127058180108607872981165519405056 : Int) = (-10655991522365681914699608912151046899543250543542935402896132534445 : Int) * 137438953472 * 36803103207503871670021688270205151127058180108607872981165519405056 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS02.v.hi + (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-10655991522365681914699608912151046899543250543542935402896132534445) (36803103207503871670021688270205151127058180108607872981165519405056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (33472227376027032432850035793494636097473794605873875281 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 33472227376027032432850035793494636097473794605873875281 ≤ (99661501944235589421534321576196717301903820609000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (17970265238038999838877777475686108948758877006156187979084726272 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (99661501944235589421534321576196717301903820609000000000 : Int) * (16136548717 : Int) * (17970265238038999838877777475686108948758877006156187979084726272 : Int) = (3141001330727632433644137556644223742807905855674916227837890625 : Int) * 33472227376027032432850035793494636097473794605873875281 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (3141001330727632433644137556644223742807905855674916227837890625) (17970265238038999838877777475686108948758877006156187979084726272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (17970265238038999838877777475686108948758877006156187979084726272 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (18401551603751935835010844135102575563529090054303936490582759702528 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-25308424001 : Int) * 17970265238038999838877777475686108948758877006156187979084726272 + (3141001330727632433644137556644223742807905855674916227837890625 : Int) * 549755813888) * (18401551603751935835010844135102575563529090054303936490582759702528 : Int) = (2369256039974723812403249591293896384761228837339271496565458980719 : Int) * 549755813888 * 17970265238038999838877777475686108948758877006156187979084726272 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (2369256039974723812403249591293896384761228837339271496565458980719) (18401551603751935835010844135102575563529090054303936490582759702528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (71881060952155999355511109902744435795035508024624751916338905088 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (99661501944235589421534321576196717301903820609000000000 : Int) * (64546194869 : Int) * (71881060952155999355511109902744435795035508024624751916338905088 : Int) = (12564005323105181105561385362165829193060132636179945810978515625 : Int) * 33472227376027032432850035793494636097473794605873875281 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (12564005323105181105561385362165829193060132636179945810978515625) (71881060952155999355511109902744435795035508024624751916338905088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (71881060952155999355511109902744435795035508024624751916338905088 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (18401551603751935835010844135102575563529090054303936490582759702528 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-25308423999 : Int) * 71881060952155999355511109902744435795035508024624751916338905088 + (12564005323105181105561385362165829193060132636179945810978515625 : Int) * 549755813888) * (18401551603751935835010844135102575563529090054303936490582759702528 : Int) = (2369256040091499018127421450870363617136316468185170996081706731281 : Int) * 549755813888 * 71881060952155999355511109902744435795035508024624751916338905088 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (2369256040091499018127421450870363617136316468185170996081706731281) (18401551603751935835010844135102575563529090054303936490582759702528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (36803103207503871670021688270205151127058180108607872981165519405056 : Nat) := by decide +kernel
  have hInt116 : (-318353224683 : Int) * 36803103207503871670021688270205151127058180108607872981165519405056 ≤ (-10655991522470195954781721789906197065468767678382382992107880285007 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-10655991522470195954781721789906197065468767678382382992107880285007 : Int) * 1099511627776 < ((-318353224683 : Int) + 1) * 36803103207503871670021688270205151127058180108607872981165519405056 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS02.v.lo + (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-318353224683) 1099511627776 := root129_rdn_cert (-318353224683 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (36803103207503871670021688270205151127058180108607872981165519405056 : Nat) := by decide +kernel
  have hInt120 : ((-318353224679 : Int) - 1) * 36803103207503871670021688270205151127058180108607872981165519405056 < (-10655991522365681914699608912151046899543250543542935402896132534445 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-10655991522365681914699608912151046899543250543542935402896132534445 : Int) * 1099511627776 ≤ (-318353224679 : Int) * 36803103207503871670021688270205151127058180108607872981165519405056 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS02.v.hi + (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-318353224679) 1099511627776 := root129_rup_cert (-318353224679 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (18401551603751935835010844135102575563529090054303936490582759702528 : Nat) := by decide +kernel
  have hInt124 : (141565484325 : Int) * 18401551603751935835010844135102575563529090054303936490582759702528 ≤ (2369256039974723812403249591293896384761228837339271496565458980719 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (2369256039974723812403249591293896384761228837339271496565458980719 : Int) * 1099511627776 < ((141565484325 : Int) + 1) * 18401551603751935835010844135102575563529090054303936490582759702528 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (141565484325) 1099511627776 := root129_rdn_cert (141565484325 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (18401551603751935835010844135102575563529090054303936490582759702528 : Nat) := by decide +kernel
  have hInt128 : ((141565484333 : Int) - 1) * 18401551603751935835010844135102575563529090054303936490582759702528 < (2369256040091499018127421450870363617136316468185170996081706731281 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (2369256040091499018127421450870363617136316468185170996081706731281 : Int) * 1099511627776 ≤ (141565484333 : Int) * 18401551603751935835010844135102575563529090054303936490582759702528 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (141565484333) 1099511627776 := root129_rup_cert (141565484333 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (4097357954031780456600058545033226547026205394126124719 : Int) * 33472227376027032432850035793494636097473794605873875281 = (4097357954031780456600058545033226547026205394126124719 : Int) * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS02.c1 = q11LiteralS005G028082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 = (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS02.c1) - q11LiteralS005G028082FS02.c0) = q11LiteralS005G028082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (33220500648078529807178107192065572433967940203000000000 : Int) * 33472227376027032432850035793494636097473794605873875281 = (33220500648078529807178107192065572433967940203000000000 : Int) * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS02.s1 = q11LiteralS005G028082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 = (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS02.s1) - q11LiteralS005G028082FS02.s0) = q11LiteralS005G028082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-318353224683 : Int) * 1099511627776 = (-318353224683 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS02.v.lo + (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G028082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-318353224679 : Int) * 1099511627776 = (-318353224679 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS02.v.hi + (q11LiteralS005G028082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G028082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (141565484325 : Int) * 1099511627776 = (141565484325 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G028082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (141565484333 : Int) * 1099511627776 = (141565484333 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G028082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G028082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G028082FS04 : FS := ⟨((-68433916279423519837651805377377545119105804508205524878748594930693405759 : Rat) / 107873015030313010997037160218295404450684552338785477369251405069306594241), ((330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Rat) / 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801), ((-83386968252785095081702607345442974397385653374912005777002446244000000000 : Rat) / 107873015030313010997037160218295404450684552338785477369251405069306594241), ((109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Rat) / 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801), ⟨((-2569169321 : Rat) / 8589934592), ((-328853673083 : Rat) / 1099511627776)⟩, ⟨((1412283605 : Rat) / 17179869184), ((22596537683 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G028082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 4 = q11LiteralS005G028082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 3 q11LiteralS005G028082FS03 q11LiteralS005G028082FS04
    q11LiteralS005G028082FS03_exact ?_
  have hBridge1 : q11LiteralS005G028082FS04.c0 = N3.frac (-68433916279423519837651805377377545119105804508205524878748594930693405759) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS04.c1 = N3.frac (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS04.s0 = N3.frac (-83386968252785095081702607345442974397385653374912005777002446244000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS04.s1 = N3.frac (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS04.v.lo = N3.frac (-2569169321) (8589934592) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS04.v.hi = N3.frac (-328853673083) (1099511627776) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS04.d.lo = N3.frac (1412283605) (17179869184) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS04.d.hi = N3.frac (22596537683) (274877906944) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS03.c0 = N3.frac (4097357954031780456600058545033226547026205394126124719) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS03.c1 = N3.frac (-68433916279423519837651805377377545119105804508205524878748594930693405759) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS03.s0 = N3.frac (33220500648078529807178107192065572433967940203000000000) (33472227376027032432850035793494636097473794605873875281) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS03.s1 = N3.frac (-83386968252785095081702607345442974397385653374912005777002446244000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS03.v.lo = N3.frac (-318353224683) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS03.v.hi = N3.frac (-318353224679) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS03.d.lo = N3.frac (141565484325) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS03.d.hi = N3.frac (141565484333) (1099511627776) := by simp only [q11LiteralS005G028082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) = (372658503203875206601014175845181472458633984301627428732010505078088755728909920881203626398 : Int) * 3222761778547554161 * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS03.c1) = N3.frac (372658503203875206601014175845181472458633984301627428732010505078088755728909920881203626398) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((372658503203875206601014175845181472458633984301627428732010505078088755728909920881203626398 : Int) * 33472227376027032432850035793494636097473794605873875281 - (4097357954031780456600058545033226547026205394126124719 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) * (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) = (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS03.c1) - q11LiteralS005G028082FS03.c0) = N3.frac (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) = (454085699975283160753086050187762141568761410308544190940148427635433178760162042568000000000 : Int) * 3222761778547554161 * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS03.s1) = N3.frac (454085699975283160753086050187762141568761410308544190940148427635433178760162042568000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33472227376027032432850035793494636097473794605873875281 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((454085699975283160753086050187762141568761410308544190940148427635433178760162042568000000000 : Int) * 33472227376027032432850035793494636097473794605873875281 - (33220500648078529807178107192065572433967940203000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) * (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) = (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 * 33472227376027032432850035793494636097473794605873875281 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS03.s1) - q11LiteralS005G028082FS03.s0) = N3.frac (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) = (-333547873011140380326810429381771897589542613499648023108009784976000000000 : Int) * 1 * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) = N3.frac (-333547873011140380326810429381771897589542613499648023108009784976000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 1 < (0 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge70 : q11LiteralS005G028082FS03.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * (16551953917 : Int) * (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) = (-1132715028616854195678748004098205921122027552467028696157843755921337060978750408003 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-1132715028616854195678748004098205921122027552467028696157843755921337060978750408003) (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (59303817174542186352072058372389245821796223629757944020567411299164215764766328619008 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-318353224683 : Int) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 + (-1132715028616854195678748004098205921122027552467028696157843755921337060978750408003 : Int) * 1099511627776) * (59303817174542186352072058372389245821796223629757944020567411299164215764766328619008 : Int) = (-17737218609897364120718384459186736070738582518166837454214274034731872222198668629303 : Int) * 1099511627776 * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS03.v.lo + (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-17737218609897364120718384459186736070738582518166837454214274034731872222198668629303) (59303817174542186352072058372389245821796223629757944020567411299164215764766328619008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (29651908587271093176036029186194622910898111814878972010283705649582107882383164309504 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * (4137988479 : Int) * (29651908587271093176036029186194622910898111814878972010283705649582107882383164309504 : Int) = (-283178757137105069849831121065138528936162501836980722912409557760647116512014250561 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-283178757137105069849831121065138528936162501836980722912409557760647116512014250561) (29651908587271093176036029186194622910898111814878972010283705649582107882383164309504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (29651908587271093176036029186194622910898111814878972010283705649582107882383164309504 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-318353224679 : Int) * 29651908587271093176036029186194622910898111814878972010283705649582107882383164309504 + (-283178757137105069849831121065138528936162501836980722912409557760647116512014250561 : Int) * 1099511627776) * (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) = (-35474437219294802265036093354547671695226605873411830894565200635107990229189417475883 : Int) * 1099511627776 * 29651908587271093176036029186194622910898111814878972010283705649582107882383164309504 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS03.v.hi + (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-35474437219294802265036093354547671695226605873411830894565200635107990229189417475883) (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-333547873011140380326810429381771897589542613499648023108009784976000000000 : Int) * 1 < (0 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (14478470989878463464861342376071593218211968659608873051896340649210013614444904448 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-333547873011140380326810429381771897589542613499648023108009784976000000000 : Int) * (16551953917 : Int) * (14478470989878463464861342376071593218211968659608873051896340649210013614444904448 : Int) = (-673934206932832471043361770840096587977020595673085470483878060853006707884765625 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-673934206932832471043361770840096587977020595673085470483878060853006707884765625) (14478470989878463464861342376071593218211968659608873051896340649210013614444904448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (14478470989878463464861342376071593218211968659608873051896340649210013614444904448 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((141565484325 : Int) * 14478470989878463464861342376071593218211968659608873051896340649210013614444904448 + (-673934206932832471043361770840096587977020595673085470483878060853006707884765625 : Int) * 1099511627776) * (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) = (9750226595170502355357397099603540408275166509882061411850472946815317254651420772325 : Int) * 1099511627776 * 14478470989878463464861342376071593218211968659608873051896340649210013614444904448 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (9750226595170502355357397099603540408275166509882061411850472946815317254651420772325) (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (3619617747469615866215335594017898304552992164902218262974085162302503403611226112 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-333547873011140380326810429381771897589542613499648023108009784976000000000 : Int) * (4137988479 : Int) * (3619617747469615866215335594017898304552992164902218262974085162302503403611226112 : Int) = (-168483551723029044487795387158058496683532129582653001730477327008051183044921875 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-168483551723029044487795387158058496683532129582653001730477327008051183044921875) (3619617747469615866215335594017898304552992164902218262974085162302503403611226112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (3619617747469615866215335594017898304552992164902218262974085162302503403611226112 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((141565484333 : Int) * 3619617747469615866215335594017898304552992164902218262974085162302503403611226112 + (-168483551723029044487795387158058496683532129582653001730477327008051183044921875 : Int) * 1099511627776) * (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Int) = (9750226596367034348611041567906648119403301643077080444060404788877338280181873526253 : Int) * 1099511627776 * 3619617747469615866215335594017898304552992164902218262974085162302503403611226112 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (9750226596367034348611041567906648119403301643077080444060404788877338280181873526253) (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (59303817174542186352072058372389245821796223629757944020567411299164215764766328619008 : Nat) := by decide +kernel
  have hInt116 : (-328853673088 : Int) * 59303817174542186352072058372389245821796223629757944020567411299164215764766328619008 ≤ (-17737218609897364120718384459186736070738582518166837454214274034731872222198668629303 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-17737218609897364120718384459186736070738582518166837454214274034731872222198668629303 : Int) * 1099511627776 < ((-328853673088 : Int) + 1) * 59303817174542186352072058372389245821796223629757944020567411299164215764766328619008 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS03.v.lo + (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-328853673088) 1099511627776 := root129_rdn_cert (-328853673088 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Nat) := by decide +kernel
  have hInt120 : ((-328853673083 : Int) - 1) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 < (-35474437219294802265036093354547671695226605873411830894565200635107990229189417475883 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-35474437219294802265036093354547671695226605873411830894565200635107990229189417475883 : Int) * 1099511627776 ≤ (-328853673083 : Int) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS03.v.hi + (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-328853673083) 1099511627776 := root129_rup_cert (-328853673083 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Nat) := by decide +kernel
  have hInt124 : (90386150720 : Int) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 ≤ (9750226595170502355357397099603540408275166509882061411850472946815317254651420772325 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (9750226595170502355357397099603540408275166509882061411850472946815317254651420772325 : Int) * 1099511627776 < ((90386150720 : Int) + 1) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (90386150720) 1099511627776 := root129_rdn_cert (90386150720 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 : Nat) := by decide +kernel
  have hInt128 : ((90386150732 : Int) - 1) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 < (9750226596367034348611041567906648119403301643077080444060404788877338280181873526253 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (9750226596367034348611041567906648119403301643077080444060404788877338280181873526253 : Int) * 1099511627776 ≤ (90386150732 : Int) * 118607634349084372704144116744778491643592447259515888041134822598328431529532657238016 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (90386150732) 1099511627776 := root129_rup_cert (90386150732 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 = (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS03.c1 = q11LiteralS005G028082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 = (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS03.c1) - q11LiteralS005G028082FS03.c0) = q11LiteralS005G028082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 = (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS03.s1 = q11LiteralS005G028082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 = (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS03.s1) - q11LiteralS005G028082FS03.s0) = q11LiteralS005G028082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-328853673088 : Int) * 8589934592 = (-2569169321 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS03.v.lo + (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G028082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-328853673083 : Int) * 1099511627776 = (-328853673083 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS03.v.hi + (q11LiteralS005G028082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G028082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (90386150720 : Int) * 17179869184 = (1412283605 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G028082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (90386150732 : Int) * 274877906944 = (22596537683 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G028082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G028082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G028082FS05 : FS := ⟨((330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Rat) / 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801), ((-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Rat) / 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961), ((109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Rat) / 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801), ((272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Rat) / 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961), ⟨((-166226428983 : Rat) / 549755813888), ((-332452857959 : Rat) / 1099511627776)⟩, ⟨((10555137541 : Rat) / 137438953472), ((84441100343 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G028082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 5 = q11LiteralS005G028082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 4 q11LiteralS005G028082FS04 q11LiteralS005G028082FS05
    q11LiteralS005G028082FS04_exact ?_
  have hBridge1 : q11LiteralS005G028082FS05.c0 = N3.frac (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS05.c1 = N3.frac (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS05.s0 = N3.frac (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS05.s1 = N3.frac (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS05.v.lo = N3.frac (-166226428983) (549755813888) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS05.v.hi = N3.frac (-332452857959) (1099511627776) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS05.d.lo = N3.frac (10555137541) (137438953472) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS05.d.hi = N3.frac (84441100343) (1099511627776) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS04.c0 = N3.frac (-68433916279423519837651805377377545119105804508205524878748594930693405759) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS04.c1 = N3.frac (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS04.s0 = N3.frac (-83386968252785095081702607345442974397385653374912005777002446244000000000) (107873015030313010997037160218295404450684552338785477369251405069306594241) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS04.s1 = N3.frac (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS04.v.lo = N3.frac (-2569169321) (8589934592) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS04.v.hi = N3.frac (-328853673083) (1099511627776) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS04.d.lo = N3.frac (1412283605) (17179869184) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS04.d.hi = N3.frac (22596537683) (274877906944) := by simp only [q11LiteralS005G028082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) = (-1797581216264438338293360640261544816773059619722229935604818978593560210547833906782208022172150047966514342078 : Int) * 3222761778547554161 * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS04.c1) = N3.frac (-1797581216264438338293360640261544816773059619722229935604818978593560210547833906782208022172150047966514342078) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1797581216264438338293360640261544816773059619722229935604818978593560210547833906782208022172150047966514342078 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 - (-68433916279423519837651805377377545119105804508205524878748594930693405759 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) * (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) = (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS04.c1) - q11LiteralS005G028082FS04.c0) = N3.frac (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) = (-593840620955049415593475258773513028997804784547832855843235156582974965438046780112678641682959406810000000000 : Int) * 3222761778547554161 * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS04.s1) = N3.frac (-593840620955049415593475258773513028997804784547832855843235156582974965438046780112678641682959406810000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (107873015030313010997037160218295404450684552338785477369251405069306594241 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-593840620955049415593475258773513028997804784547832855843235156582974965438046780112678641682959406810000000000 : Int) * 107873015030313010997037160218295404450684552338785477369251405069306594241 - (-83386968252785095081702607345442974397385653374912005777002446244000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) * (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) = (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 * 107873015030313010997037160218295404450684552338785477369251405069306594241 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS04.s1) - q11LiteralS005G028082FS04.s0) = N3.frac (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) = (545255763498919837147288862484664343621499596844750560581698547335728683625506383025000000000 : Int) * 1 * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) = N3.frac (545255763498919837147288862484664343621499596844750560581698547335728683625506383025000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 ≤ (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G028082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * (-3790498219 : Int) * (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) = (-1251253130634322728113840712223497908017974999779406866966121779078709810399044178071816628218980192581 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-1251253130634322728113840712223497908017974999779406866966121779078709810399044178071816628218980192581) (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-2569169321 : Int) * 382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 + (-1251253130634322728113840712223497908017974999779406866966121779078709810399044178071816628218980192581 : Int) * 8589934592) * (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) = (-115576913518075909076109771062522364309294411365747553223487109872465470181903287674806175508494990704069 : Int) * 8589934592 * 382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS04.v.lo + (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-115576913518075909076109771062522364309294411365747553223487109872465470181903287674806175508494990704069) (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (191122075312086564681114918231435418506367687880100712123908784678618513549889745139026107104255214092288 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * (-1895249109 : Int) * (191122075312086564681114918231435418506367687880100712123908784678618513549889745139026107104255214092288 : Int) = (-625626565152110088691273926808698975155601062245531703062389391663349468791386711621680833889189189691 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-625626565152110088691273926808698975155601062245531703062389391663349468791386711621680833889189189691) (191122075312086564681114918231435418506367687880100712123908784678618513549889745139026107104255214092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (191122075312086564681114918231435418506367687880100712123908784678618513549889745139026107104255214092288 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-328853673083 : Int) * 191122075312086564681114918231435418506367687880100712123908784678618513549889745139026107104255214092288 + (-625626565152110088691273926808698975155601062245531703062389391663349468791386711621680833889189189691 : Int) * 1099511627776) * (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Int) = (-115576913516007561376496585196632222044082383382829866871412623930020300856336708554057495350257397956865 : Int) * 1099511627776 * 191122075312086564681114918231435418506367687880100712123908784678618513549889745139026107104255214092288 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS04.v.hi + (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-115576913516007561376496585196632222044082383382829866871412623930020300856336708554057495350257397956865) (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 ≤ (545255763498919837147288862484664343621499596844750560581698547335728683625506383025000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (746570606687838143285605149341544603540498780781643406734018690150853568554256816949320730875996930048 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (545255763498919837147288862484664343621499596844750560581698547335728683625506383025000000000 : Int) * (-3790498219 : Int) * (746570606687838143285605149341544603540498780781643406734018690150853568554256816949320730875996930048 : Int) = (-4036701172738556349864391550638000213496285609275869178484726460294856973339250796541785805615234375 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-4036701172738556349864391550638000213496285609275869178484726460294856973339250796541785805615234375) (746570606687838143285605149341544603540498780781643406734018690150853568554256816949320730875996930048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (746570606687838143285605149341544603540498780781643406734018690150853568554256816949320730875996930048 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (5972564853502705146284841194732356828323990246253147253872149521206828548434054535594565847007975440384 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((1412283605 : Int) * 746570606687838143285605149341544603540498780781643406734018690150853568554256816949320730875996930048 + (-4036701172738556349864391550638000213496285609275869178484726460294856973339250796541785805615234375 : Int) * 17179869184) * (5972564853502705146284841194732356828323990246253147253872149521206828548434054535594565847007975440384 : Int) = (458685415665427864311364573398104046261515991568166249819349518014926676989980950578980196440857822605 : Int) * 17179869184 * 746570606687838143285605149341544603540498780781643406734018690150853568554256816949320730875996930048 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (458685415665427864311364573398104046261515991568166249819349518014926676989980950578980196440857822605) (5972564853502705146284841194732356828323990246253147253872149521206828548434054535594565847007975440384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (373285303343919071642802574670772301770249390390821703367009345075426784277128408474660365437998465024 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (545255763498919837147288862484664343621499596844750560581698547335728683625506383025000000000 : Int) * (-1895249109 : Int) * (373285303343919071642802574670772301770249390390821703367009345075426784277128408474660365437998465024 : Int) = (-2018350585836801843390281871854850826977962781570063889198661510829363499037077855667859325634765625 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-2018350585836801843390281871854850826977962781570063889198661510829363499037077855667859325634765625) (373285303343919071642802574670772301770249390390821703367009345075426784277128408474660365437998465024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (373285303343919071642802574670772301770249390390821703367009345075426784277128408474660365437998465024 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (95561037656043282340557459115717709253183843940050356061954392339309256774944872569513053552127607046144 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((22596537683 : Int) * 373285303343919071642802574670772301770249390390821703367009345075426784277128408474660365437998465024 + (-2018350585836801843390281871854850826977962781570063889198661510829363499037077855667859325634765625 : Int) * 274877906944) * (95561037656043282340557459115717709253183843940050356061954392339309256774944872569513053552127607046144 : Int) = (7338966651826106859185698938026912340308575015573640631060665696400146540323812399722194857488169722083 : Int) * 274877906944 * 373285303343919071642802574670772301770249390390821703367009345075426784277128408474660365437998465024 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (7338966651826106859185698938026912340308575015573640631060665696400146540323812399722194857488169722083) (95561037656043282340557459115717709253183843940050356061954392339309256774944872569513053552127607046144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Nat) := by decide +kernel
  have hInt116 : (-332452857966 : Int) * 382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 ≤ (-115576913518075909076109771062522364309294411365747553223487109872465470181903287674806175508494990704069 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-115576913518075909076109771062522364309294411365747553223487109872465470181903287674806175508494990704069 : Int) * 1099511627776 < ((-332452857966 : Int) + 1) * 382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS04.v.lo + (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-332452857966) 1099511627776 := root129_rdn_cert (-332452857966 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 : Nat) := by decide +kernel
  have hInt120 : ((-332452857959 : Int) - 1) * 382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 < (-115576913516007561376496585196632222044082383382829866871412623930020300856336708554057495350257397956865 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-115576913516007561376496585196632222044082383382829866871412623930020300856336708554057495350257397956865 : Int) * 1099511627776 ≤ (-332452857959 : Int) * 382244150624173129362229836462870837012735375760201424247817569357237027099779490278052214208510428184576 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS04.v.hi + (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-332452857959) 1099511627776 := root129_rup_cert (-332452857959 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (5972564853502705146284841194732356828323990246253147253872149521206828548434054535594565847007975440384 : Nat) := by decide +kernel
  have hInt124 : (84441100328 : Int) * 5972564853502705146284841194732356828323990246253147253872149521206828548434054535594565847007975440384 ≤ (458685415665427864311364573398104046261515991568166249819349518014926676989980950578980196440857822605 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (458685415665427864311364573398104046261515991568166249819349518014926676989980950578980196440857822605 : Int) * 1099511627776 < ((84441100328 : Int) + 1) * 5972564853502705146284841194732356828323990246253147253872149521206828548434054535594565847007975440384 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (84441100328) 1099511627776 := root129_rdn_cert (84441100328 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (95561037656043282340557459115717709253183843940050356061954392339309256774944872569513053552127607046144 : Nat) := by decide +kernel
  have hInt128 : ((84441100343 : Int) - 1) * 95561037656043282340557459115717709253183843940050356061954392339309256774944872569513053552127607046144 < (7338966651826106859185698938026912340308575015573640631060665696400146540323812399722194857488169722083 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (7338966651826106859185698938026912340308575015573640631060665696400146540323812399722194857488169722083 : Int) * 1099511627776 ≤ (84441100343 : Int) * 95561037656043282340557459115717709253183843940050356061954392339309256774944872569513053552127607046144 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (84441100343) 1099511627776 := root129_rup_cert (84441100343 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 = (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS04.c1 = q11LiteralS005G028082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 = (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS04.c1) - q11LiteralS005G028082FS04.c0) = q11LiteralS005G028082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 = (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS04.s1 = q11LiteralS005G028082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 = (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS04.s1) - q11LiteralS005G028082FS04.s0) = q11LiteralS005G028082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-332452857966 : Int) * 549755813888 = (-166226428983 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS04.v.lo + (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G028082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-332452857959 : Int) * 1099511627776 = (-332452857959 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS04.v.hi + (q11LiteralS005G028082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G028082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (84441100328 : Int) * 137438953472 = (10555137541 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G028082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (84441100343 : Int) * 1099511627776 = (84441100343 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G028082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G028082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G028082FS06 : FS := ⟨((-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Rat) / 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961), ((2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Rat) / 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721), ((272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Rat) / 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961), ((-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Rat) / 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721), ⟨((-40510863795 : Rat) / 137438953472), ((-20255431897 : Rat) / 68719476736)⟩, ⟨((71867735615 : Rat) / 1099511627776), ((4491733477 : Rat) / 68719476736)⟩⟩
theorem q11LiteralS005G028082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 6 = q11LiteralS005G028082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 5 q11LiteralS005G028082FS05 q11LiteralS005G028082FS06
    q11LiteralS005G028082FS05_exact ?_
  have hBridge1 : q11LiteralS005G028082FS06.c0 = N3.frac (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS06.c1 = N3.frac (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS06.s0 = N3.frac (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS06.s1 = N3.frac (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS06.v.lo = N3.frac (-40510863795) (137438953472) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS06.v.hi = N3.frac (-20255431897) (68719476736) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS06.d.lo = N3.frac (71867735615) (1099511627776) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS06.d.hi = N3.frac (4491733477) (68719476736) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS05.c0 = N3.frac (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS05.c1 = N3.frac (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS05.s0 = N3.frac (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000) (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS05.s1 = N3.frac (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS05.v.lo = N3.frac (-166226428983) (549755813888) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS05.v.hi = N3.frac (-332452857959) (1099511627776) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS05.d.lo = N3.frac (10555137541) (137438953472) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS05.d.hi = N3.frac (84441100343) (1099511627776) := by simp only [q11LiteralS005G028082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) = (5918267542244871380076951972230169572751627650042041646939308007543410934387244652907823818632540570159461181189210011354986286558 : Int) * 3222761778547554161 * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS05.c1) = N3.frac (5918267542244871380076951972230169572751627650042041646939308007543410934387244652907823818632540570159461181189210011354986286558) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((5918267542244871380076951972230169572751627650042041646939308007543410934387244652907823818632540570159461181189210011354986286558 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 - (330102550731292858606099957706772875288343460841342995752010872816270754828454960440601813199 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) * (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) = (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS05.c1) - q11LiteralS005G028082FS05.c0) = N3.frac (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) = (-1482448846449137606413188635963825439079555679654556458858979373388754360472514447913239057571132603819415950992511316308000000000 : Int) * 3222761778547554161 * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS05.s1) = N3.frac (-1482448846449137606413188635963825439079555679654556458858979373388754360472514447913239057571132603819415950992511316308000000000) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1482448846449137606413188635963825439079555679654556458858979373388754360472514447913239057571132603819415950992511316308000000000 : Int) * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 - (109051152699783967429457772496932868724299919368950112116339709467145736725101276605000000000 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) * (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) = (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 * 347649029776378601456808461501051021525868578246628589338631690550061673184045039559398186801 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS05.s1) - q11LiteralS005G028082FS05.s0) = N3.frac (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) = (1633395390807869779213749363399810640686171559752180509665863082817089196984003847002356889941346135484000000000 : Int) * 1 * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) = N3.frac (1633395390807869779213749363399810640686171559752180509665863082817089196984003847002356889941346135484000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 1 < (0 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge70 : q11LiteralS005G028082FS05.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * (-8624410377 : Int) * (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) = (9373124084404267044437009207046239376929037412134486190927372173978332777813387324608458923304712646926727020168415471703 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (9373124084404267044437009207046239376929037412134486190927372173978332777813387324608458923304712646926727020168415471703) (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-166226428983 : Int) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 + (9373124084404267044437009207046239376929037412134486190927372173978332777813387324608458923304712646926727020168415471703 : Int) * 549755813888) * (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) = (-363103735284753399038325389048126627397286834012982218562277688680459491890216891495578833252043753792305433134351948881623 : Int) * 549755813888 * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS05.v.lo + (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-363103735284753399038325389048126627397286834012982218562277688680459491890216891495578833252043753792305433134351948881623) (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (615940919352479689677710288985205536434552858520160454318212845243193161946990381574091645161831233566399334250242132410368 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * (-4312205189 : Int) * (615940919352479689677710288985205536434552858520160454318212845243193161946990381574091645161831233566399334250242132410368 : Int) = (4686562042745540182771263864020737890280185818827190407287579725841654181068855334090675537246403796008901022075836321371 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (4686562042745540182771263864020737890280185818827190407287579725841654181068855334090675537246403796008901022075836321371) (615940919352479689677710288985205536434552858520160454318212845243193161946990381574091645161831233566399334250242132410368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (615940919352479689677710288985205536434552858520160454318212845243193161946990381574091645161831233566399334250242132410368 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-332452857959 : Int) * 615940919352479689677710288985205536434552858520160454318212845243193161946990381574091645161831233566399334250242132410368 + (4686562042745540182771263864020737890280185818827190407287579725841654181068855334090675537246403796008901022075836321371 : Int) * 1099511627776) * (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) = (-363103735275823855678632695909155025981334244670327990944090313913069643749825234119394011174688151925925883278251491907857 : Int) * 1099511627776 * 615940919352479689677710288985205536434552858520160454318212845243193161946990381574091645161831233566399334250242132410368 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS05.v.hi + (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-363103735275823855678632695909155025981334244670327990944090313913069643749825234119394011174688151925925883278251491907857) (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 ≤ (1633395390807869779213749363399810640686171559752180509665863082817089196984003847002356889941346135484000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (300752402027577973475444477043557390837184012949297096835064865841402911106928897252974436114175407014843424926876041216 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1633395390807869779213749363399810640686171559752180509665863082817089196984003847002356889941346135484000000000 : Int) * (-4312205189 : Int) * (300752402027577973475444477043557390837184012949297096835064865841402911106928897252974436114175407014843424926876041216 : Int) = (-3439226601528505353496979660643608460148595468997840013596581758734076549370246356952893298845202495644141516833984375 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 * 549755813888 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-3439226601528505353496979660643608460148595468997840013596581758734076549370246356952893298845202495644141516833984375) (300752402027577973475444477043557390837184012949297096835064865841402911106928897252974436114175407014843424926876041216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (300752402027577973475444477043557390837184012949297096835064865841402911106928897252974436114175407014843424926876041216 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (153985229838119922419427572246301384108638214630040113579553211310798290486747595393522911290457808391599833562560533102592 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((10555137541 : Int) * 300752402027577973475444477043557390837184012949297096835064865841402911106928897252974436114175407014843424926876041216 + (-3439226601528505353496979660643608460148595468997840013596581758734076549370246356952893298845202495644141516833984375 : Int) * 137438953472) * (153985229838119922419427572246301384108638214630040113579553211310798290486747595393522911290457808391599833562560533102592 : Int) = (10064986587763100317770212669789187816847197767110212759185228507577716345495162414976120139458301006675046421889793124901 : Int) * 137438953472 * 300752402027577973475444477043557390837184012949297096835064865841402911106928897252974436114175407014843424926876041216 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (10064986587763100317770212669789187816847197767110212759185228507577716345495162414976120139458301006675046421889793124901) (153985229838119922419427572246301384108638214630040113579553211310798290486747595393522911290457808391599833562560533102592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (601504804055155946950888954087114781674368025898594193670129731682805822213857794505948872228350814029686849853752082432 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1633395390807869779213749363399810640686171559752180509665863082817089196984003847002356889941346135484000000000 : Int) * (-8624410377 : Int) * (601504804055155946950888954087114781674368025898594193670129731682805822213857794505948872228350814029686849853752082432 : Int) = (-6878453202259454363826054155655503363949627148598135320282919127982868390333710879440940969271285416121610115951171875 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-6878453202259454363826054155655503363949627148598135320282919127982868390333710879440940969271285416121610115951171875) (601504804055155946950888954087114781674368025898594193670129731682805822213857794505948872228350814029686849853752082432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (601504804055155946950888954087114781674368025898594193670129731682805822213857794505948872228350814029686849853752082432 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((84441100343 : Int) * 601504804055155946950888954087114781674368025898594193670129731682805822213857794505948872228350814029686849853752082432 + (-6878453202259454363826054155655503363949627148598135320282919127982868390333710879440940969271285416121610115951171875 : Int) * 1099511627776) * (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Int) = (80519892720544048015656373890333748353151510885712872907247410333898035038351247158104243375884851203245592150853487433623 : Int) * 1099511627776 * 601504804055155946950888954087114781674368025898594193670129731682805822213857794505948872228350814029686849853752082432 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (80519892720544048015656373890333748353151510885712872907247410333898035038351247158104243375884851203245592150853487433623) (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Nat) := by decide +kernel
  have hInt116 : (-324086910360 : Int) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 ≤ (-363103735284753399038325389048126627397286834012982218562277688680459491890216891495578833252043753792305433134351948881623 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-363103735284753399038325389048126627397286834012982218562277688680459491890216891495578833252043753792305433134351948881623 : Int) * 1099511627776 < ((-324086910360 : Int) + 1) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS05.v.lo + (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-324086910360) 1099511627776 := root129_rdn_cert (-324086910360 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Nat) := by decide +kernel
  have hInt120 : ((-324086910352 : Int) - 1) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 < (-363103735275823855678632695909155025981334244670327990944090313913069643749825234119394011174688151925925883278251491907857 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-363103735275823855678632695909155025981334244670327990944090313913069643749825234119394011174688151925925883278251491907857 : Int) * 1099511627776 ≤ (-324086910352 : Int) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS05.v.hi + (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-324086910352) 1099511627776 := root129_rup_cert (-324086910352 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (153985229838119922419427572246301384108638214630040113579553211310798290486747595393522911290457808391599833562560533102592 : Nat) := by decide +kernel
  have hInt124 : (71867735615 : Int) * 153985229838119922419427572246301384108638214630040113579553211310798290486747595393522911290457808391599833562560533102592 ≤ (10064986587763100317770212669789187816847197767110212759185228507577716345495162414976120139458301006675046421889793124901 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (10064986587763100317770212669789187816847197767110212759185228507577716345495162414976120139458301006675046421889793124901 : Int) * 1099511627776 < ((71867735615 : Int) + 1) * 153985229838119922419427572246301384108638214630040113579553211310798290486747595393522911290457808391599833562560533102592 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (71867735615) 1099511627776 := root129_rdn_cert (71867735615 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 : Nat) := by decide +kernel
  have hInt128 : ((71867735632 : Int) - 1) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 < (80519892720544048015656373890333748353151510885712872907247410333898035038351247158104243375884851203245592150853487433623 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (80519892720544048015656373890333748353151510885712872907247410333898035038351247158104243375884851203245592150853487433623 : Int) * 1099511627776 ≤ (71867735632 : Int) * 1231881838704959379355420577970411072869105717040320908636425690486386323893980763148183290323662467132798668500484264820736 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (71867735632) 1099511627776 := root129_rup_cert (71867735632 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 = (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS05.c1 = q11LiteralS005G028082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 = (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS05.c1) - q11LiteralS005G028082FS05.c0) = q11LiteralS005G028082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 = (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS05.s1 = q11LiteralS005G028082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 = (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS05.s1) - q11LiteralS005G028082FS05.s0) = q11LiteralS005G028082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-324086910360 : Int) * 137438953472 = (-40510863795 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS05.v.lo + (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G028082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-324086910352 : Int) * 68719476736 = (-20255431897 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS05.v.hi + (q11LiteralS005G028082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G028082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (71867735615 : Int) * 1099511627776 = (71867735615 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G028082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (71867735632 : Int) * 68719476736 = (4491733477 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G028082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G028082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G028082FS07 : FS := ⟨((2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Rat) / 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721), ((-2270185577051841884744191692577265771510896179403250140662279366862793515422963114784180792971671794767745165137804430297803897760278784713385633919 : Rat) / 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081), ((-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Rat) / 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721), ((11412993608412084281313973376858926190170853984994961486809970367248855790884754443047530353916977258096259748473872342023741417805355038392000000000 : Rat) / 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081), ⟨((-164105338381 : Rat) / 549755813888), ((-328210676753 : Rat) / 1099511627776)⟩, ⟨((102187026725 : Rat) / 1099511627776), ((25546756687 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G028082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 7 = q11LiteralS005G028082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S 6 q11LiteralS005G028082FS06 q11LiteralS005G028082FS07
    q11LiteralS005G028082FS06_exact ?_
  have hBridge1 : q11LiteralS005G028082FS07.c0 = N3.frac (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G028082FS07.c1 = N3.frac (-2270185577051841884744191692577265771510896179403250140662279366862793515422963114784180792971671794767745165137804430297803897760278784713385633919) (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G028082FS07.s0 = N3.frac (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G028082FS07.s1 = N3.frac (11412993608412084281313973376858926190170853984994961486809970367248855790884754443047530353916977258096259748473872342023741417805355038392000000000) (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G028082FS07.v.lo = N3.frac (-164105338381) (549755813888) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G028082FS07.v.hi = N3.frac (-328210676753) (1099511627776) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G028082FS07.d.lo = N3.frac (102187026725) (1099511627776) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G028082FS07.d.hi = N3.frac (25546756687) (274877906944) := by simp only [q11LiteralS005G028082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G028082FS06.c0 = N3.frac (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G028082FS06.c1 = N3.frac (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G028082FS06.s0 = N3.frac (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000) (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G028082FS06.s1 = N3.frac (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G028082FS06.v.lo = N3.frac (-40510863795) (137438953472) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G028082FS06.v.hi = N3.frac (-20255431897) (68719476736) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G028082FS06.d.lo = N3.frac (71867735615) (1099511627776) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G028082FS06.d.hi = N3.frac (4491733477) (68719476736) := by simp only [q11LiteralS005G028082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5445523557095108322 : Int) * (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) = (-13558039008072111269465005846500669456135937586395306297895022395428302809453743297499582961338393522249122642696578940080511801426557569426771267838 : Int) * 3222761778547554161 * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS06.c1) = N3.frac (-13558039008072111269465005846500669456135937586395306297895022395428302809453743297499582961338393522249122642696578940080511801426557569426771267838) (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-13558039008072111269465005846500669456135937586395306297895022395428302809453743297499582961338393522249122642696578940080511801426557569426771267838 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 - (-1086813321105518520995236403631334225519894623647787277704975584324323343572892151188094945091075023983257171039 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) * (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) = (-2270185577051841884744191692577265771510896179403250140662279366862793515422963114784180792971671794767745165137804430297803897760278784713385633919 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS06.c1) - q11LiteralS005G028082FS06.c0) = N3.frac (-2270185577051841884744191692577265771510896179403250140662279366862793515422963114784180792971671794767745165137804430297803897760278784713385633919) (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2722761778547554161 : Int) * (3222761778547554161 : Int) = (-5445523557095108322 : Int) * 1 * 3222761778547554161 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G028082C) = N3.frac (-5445523557095108322) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-5445523557095108322 : Int) * (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) = (14240453701802126290394697117162188595950783258361197883550684663199420108914135900136527275559566240389425112145136336593547481159371317186000000000 : Int) * 3222761778547554161 * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS06.s1) = N3.frac (14240453701802126290394697117162188595950783258361197883550684663199420108914135900136527275559566240389425112145136336593547481159371317186000000000) (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((14240453701802126290394697117162188595950783258361197883550684663199420108914135900136527275559566240389425112145136336593547481159371317186000000000 : Int) * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 - (272232565134644963202291560566635106781028593292030084944310513802848199497333974500392814990224355914000000000 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) * (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) = (11412993608412084281313973376858926190170853984994961486809970367248855790884754443047530353916977258096259748473872342023741417805355038392000000000 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 * 1120390005512453516853766430331607873876333284934226784240696079438190576087418560881072417326924976016742828961 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS06.s1) - q11LiteralS005G028082FS06.s0) = N3.frac (11412993608412084281313973376858926190170853984994961486809970367248855790884754443047530353916977258096259748473872342023741417805355038392000000000) (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) = (-18305526524209998219959729487184727533179492013502363841603739751187258574508969593675018392159626621210948466552754541591000000000 : Int) * 1 * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) = N3.frac (-18305526524209998219959729487184727533179492013502363841603739751187258574508969593675018392159626621210948466552754541591000000000) (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 ≤ (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G028082FS06.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * (-5980455295 : Int) * (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) = (-14889889893139113114078104367488410221684078948832524304779928581848010127515753809608414078160053782111200268373533495607468931049089212305 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-14889889893139113114078104367488410221684078948832524304779928581848010127515753809608414078160053782111200268373533495607468931049089212305) (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-40510863795 : Int) * 3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 + (-14889889893139113114078104367488410221684078948832524304779928581848010127515753809608414078160053782111200268373533495607468931049089212305 : Int) * 137438953472) * (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) = (-1185086729616694593433111570326203987428416705442057843139200515505974663863650319790950667676568296333295643671533672236258457535673179741865 : Int) * 137438953472 * 3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 := by decide +kernel
  have hBridge80 : (q11LiteralS005G028082FS06.v.lo + (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-1185086729616694593433111570326203987428416705442057843139200515505974663863650319790950667676568296333295643671533672236258457535673179741865) (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * (-2990227647 : Int) * (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 : Int) = (-7444944945324677266194097116315839327239236853542889421256412334092603936977276990001587165168870593534940063596672965623431962685798034513 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-7444944945324677266194097116315839327239236853542889421256412334092603936977276990001587165168870593534940063596672965623431962685798034513) (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-20255431897 : Int) * 1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 + (-7444944945324677266194097116315839327239236853542889421256412334092603936977276990001587165168870593534940063596672965623431962685798034513 : Int) * 68719476736) * (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 : Int) = (-592543364792659417078381955269357011420667273465504828395920470540862720549218581316964309496601234577245794680256695355213346287707815872409 : Int) * 68719476736 * 1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 := by decide +kernel
  have hBridge90 : (q11LiteralS005G028082FS06.v.hi + (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-592543364792659417078381955269357011420667273465504828395920470540862720549218581316964309496601234577245794680256695355213346287707815872409) (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-18305526524209998219959729487184727533179492013502363841603739751187258574508969593675018392159626621210948466552754541591000000000 : Int) * 1 < (0 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge94 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (3877013384243384895969221753222409820276611542723420461837909308726523239238836204338748972567499871343903534815178626628318156588113199104 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-18305526524209998219959729487184727533179492013502363841603739751187258574508969593675018392159626621210948466552754541591000000000 : Int) * (-2990227647 : Int) * (3877013384243384895969221753222409820276611542723420461837909308726523239238836204338748972567499871343903534815178626628318156588113199104 : Int) = (106909553721844827170203848318790829034912943031622003240266858247252034499286192047830852205994538203012060007379494949746522590580078125 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 * 549755813888 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (106909553721844827170203848318790829034912943031622003240266858247252034499286192047830852205994538203012060007379494949746522590580078125) (3877013384243384895969221753222409820276611542723420461837909308726523239238836204338748972567499871343903534815178626628318156588113199104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (3877013384243384895969221753222409820276611542723420461837909308726523239238836204338748972567499871343903534815178626628318156588113199104 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((71867735615 : Int) * 3877013384243384895969221753222409820276611542723420461837909308726523239238836204338748972567499871343903534815178626628318156588113199104 + (106909553721844827170203848318790829034912943031622003240266858247252034499286192047830852205994538203012060007379494949746522590580078125 : Int) * 1099511627776) * (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Int) = (368971815623465289890576650582838830218703334822928089503284378837763070340275712592805152963158026020833646903777517836432287955603513818415 : Int) * 1099511627776 * 3877013384243384895969221753222409820276611542723420461837909308726523239238836204338748972567499871343903534815178626628318156588113199104 := by decide +kernel
  have hBridge104 : (q11LiteralS005G028082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (368971815623465289890576650582838830218703334822928089503284378837763070340275712592805152963158026020833646903777517836432287955603513818415) (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (7754026768486769791938443506444819640553223085446840923675818617453046478477672408677497945134999742687807069630357253256636313176226398208 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-18305526524209998219959729487184727533179492013502363841603739751187258574508969593675018392159626621210948466552754541591000000000 : Int) * (-5980455295 : Int) * (7754026768486769791938443506444819640553223085446840923675818617453046478477672408677497945134999742687807069630357253256636313176226398208 : Int) = (213819107479442635833005349410940504724483557026485201819405520872636373200109998498999535649635596703210890759311623623228893895205078125 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (213819107479442635833005349410940504724483557026485201819405520872636373200109998498999535649635596703210890759311623623228893895205078125) (7754026768486769791938443506444819640553223085446840923675818617453046478477672408677497945134999742687807069630357253256636313176226398208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (7754026768486769791938443506444819640553223085446840923675818617453046478477672408677497945134999742687807069630357253256636313176226398208 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (248128856591576633342030192206234228497703138734298909557626195758497487311285517077679934244319991766009826228171432104212362021639244742656 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((4491733477 : Int) * 7754026768486769791938443506444819640553223085446840923675818617453046478477672408677497945134999742687807069630357253256636313176226398208 + (213819107479442635833005349410940504724483557026485201819405520872636373200109998498999535649635596703210890759311623623228893895205078125 : Int) * 68719476736) * (248128856591576633342030192206234228497703138734298909557626195758497487311285517077679934244319991766009826228171432104212362021639244742656 : Int) = (23060738481447097993183397925915261242070358628335821462350515157147684604920211280504677596553938306468067727243666623194453587542320648917 : Int) * 68719476736 * 7754026768486769791938443506444819640553223085446840923675818617453046478477672408677497945134999742687807069630357253256636313176226398208 := by decide +kernel
  have hBridge114 : (q11LiteralS005G028082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (23060738481447097993183397925915261242070358628335821462350515157147684604920211280504677596553938306468067727243666623194453587542320648917) (248128856591576633342030192206234228497703138734298909557626195758497487311285517077679934244319991766009826228171432104212362021639244742656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Nat) := by decide +kernel
  have hInt116 : (-328210676762 : Int) * 3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 ≤ (-1185086729616694593433111570326203987428416705442057843139200515505974663863650319790950667676568296333295643671533672236258457535673179741865 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1185086729616694593433111570326203987428416705442057843139200515505974663863650319790950667676568296333295643671533672236258457535673179741865 : Int) * 1099511627776 < ((-328210676762 : Int) + 1) * 3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G028082FS06.v.lo + (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-328210676762) 1099511627776 := root129_rdn_cert (-328210676762 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 : Nat) := by decide +kernel
  have hInt120 : ((-328210676753 : Int) - 1) * 1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 < (-592543364792659417078381955269357011420667273465504828395920470540862720549218581316964309496601234577245794680256695355213346287707815872409 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-592543364792659417078381955269357011420667273465504828395920470540862720549218581316964309496601234577245794680256695355213346287707815872409 : Int) * 1099511627776 ≤ (-328210676753 : Int) * 1985030852732613066736241537649873827981625109874391276461009566067979898490284136621439473954559934128078609825371456833698896173113957941248 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G028082FS06.v.hi + (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-328210676753) 1099511627776 := root129_rup_cert (-328210676753 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 : Nat) := by decide +kernel
  have hInt124 : (102187026725 : Int) * 3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 ≤ (368971815623465289890576650582838830218703334822928089503284378837763070340275712592805152963158026020833646903777517836432287955603513818415 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (368971815623465289890576650582838830218703334822928089503284378837763070340275712592805152963158026020833646903777517836432287955603513818415 : Int) * 1099511627776 < ((102187026725 : Int) + 1) * 3970061705465226133472483075299747655963250219748782552922019132135959796980568273242878947909119868256157219650742913667397792346227915882496 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G028082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (102187026725) 1099511627776 := root129_rdn_cert (102187026725 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (248128856591576633342030192206234228497703138734298909557626195758497487311285517077679934244319991766009826228171432104212362021639244742656 : Nat) := by decide +kernel
  have hInt128 : ((102187026748 : Int) - 1) * 248128856591576633342030192206234228497703138734298909557626195758497487311285517077679934244319991766009826228171432104212362021639244742656 < (23060738481447097993183397925915261242070358628335821462350515157147684604920211280504677596553938306468067727243666623194453587542320648917 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (23060738481447097993183397925915261242070358628335821462350515157147684604920211280504677596553938306468067727243666623194453587542320648917 : Int) * 1099511627776 ≤ (102187026748 : Int) * 248128856591576633342030192206234228497703138734298909557626195758497487311285517077679934244319991766009826228171432104212362021639244742656 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G028082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (102187026748) 1099511627776 := root129_rup_cert (102187026748 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 = (2489758581689910134856731567205605241746745462267103913662802253561199829605239747822312595041320141180187564360605005677493143279 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge134 : q11LiteralS005G028082FS06.c1 = q11LiteralS005G028082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-2270185577051841884744191692577265771510896179403250140662279366862793515422963114784180792971671794767745165137804430297803897760278784713385633919 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 = (-2270185577051841884744191692577265771510896179403250140662279366862793515422963114784180792971671794767745165137804430297803897760278784713385633919 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS06.c1) - q11LiteralS005G028082FS06.c0) = q11LiteralS005G028082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 = (-2615075217744285459994247069597818219025641716214623405943391393026751224929852799096431198879946660172992638078964934513000000000 : Int) * 3610750086832218706579154127484569158662680110636558813823302563956494665927101116942939322970341771230011745183894994322506856721 := by decide +kernel
  have hBridge142 : q11LiteralS005G028082FS06.s1 = q11LiteralS005G028082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (11412993608412084281313973376858926190170853984994961486809970367248855790884754443047530353916977258096259748473872342023741417805355038392000000000 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 = (11412993608412084281313973376858926190170853984994961486809970367248855790884754443047530353916977258096259748473872342023741417805355038392000000000 : Int) * 11636587371730136780875987715277662687700203361718332684629745686078565101867087691327502196291868913779835415298835388022415517311721215286614366081 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G028082C) * q11LiteralS005G028082FS06.s1) - q11LiteralS005G028082FS06.s0) = q11LiteralS005G028082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-328210676762 : Int) * 549755813888 = (-164105338381 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G028082FS06.v.lo + (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G028082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-328210676753 : Int) * 1099511627776 = (-328210676753 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G028082FS06.v.hi + (q11LiteralS005G028082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G028082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (102187026725 : Int) * 1099511627776 = (102187026725 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G028082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G028082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (102187026748 : Int) * 274877906944 = (25546756687 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G028082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G028082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G028082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
