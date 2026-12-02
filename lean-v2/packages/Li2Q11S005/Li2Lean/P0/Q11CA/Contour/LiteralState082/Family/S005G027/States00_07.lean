/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.LiteralCoordinates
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

def q11LiteralS005G027082FS00 : FS := ⟨((1 : Rat) / 1), ((-2240999851248887889 : Rat) / 2740999851248887889), ((0 : Rat) / 1), ((1578290167000000000 : Rat) / 2740999851248887889), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G027082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 0 = q11LiteralS005G027082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S q11LiteralS005G027082FS00 ?_
  have hBridge1 : q11LiteralS005G027082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS00.c1 = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS00.s1 = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G027082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-2240999851248887889 : Int) * 2740999851248887889 = (-2240999851248887889 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge21 : q11LiteralS005G027082C = q11LiteralS005G027082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G027082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1578290167000000000 : Int) * 2740999851248887889 = (1578290167000000000 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge29 : q11LiteralS005G027082S = q11LiteralS005G027082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G027082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G027082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G027082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G027082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G027082FS01 : FS := ⟨((-2240999851248887889 : Rat) / 2740999851248887889), ((2531080482048649756391354259290876321 : Rat) / 7513080184546425534391354259290876321), ((1578290167000000000 : Rat) / 2740999851248887889), ((-7073896058949164849788174926000000000 : Rat) / 7513080184546425534391354259290876321), ⟨((-192477532509 : Rat) / 549755813888), ((-48119383127 : Rat) / 137438953472)⟩, ⟨((33889493205 : Rat) / 137438953472), ((135557972821 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G027082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 1 = q11LiteralS005G027082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 0 q11LiteralS005G027082FS00 q11LiteralS005G027082FS01
    q11LiteralS005G027082FS00_exact ?_
  have hBridge1 : q11LiteralS005G027082FS01.c0 = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS01.c1 = N3.frac (2531080482048649756391354259290876321) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS01.s0 = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS01.s1 = N3.frac (-7073896058949164849788174926000000000) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS01.v.lo = N3.frac (-192477532509) (549755813888) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS01.v.hi = N3.frac (-48119383127) (137438953472) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS01.d.lo = N3.frac (33889493205) (137438953472) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS01.d.hi = N3.frac (135557972821) (549755813888) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS00.c1 = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS00.s1 = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G027082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (-2240999851248887889 : Int) * (7513080184546425534391354259290876321 : Int) = (10044160666595075290782708518581752642 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS00.c1) = N3.frac (10044160666595075290782708518581752642) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((10044160666595075290782708518581752642 : Int) * 1 - (1 : Int) * 7513080184546425534391354259290876321) * (7513080184546425534391354259290876321 : Int) = (2531080482048649756391354259290876321 : Int) * 7513080184546425534391354259290876321 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS00.c1) - q11LiteralS005G027082FS00.c0) = N3.frac (2531080482048649756391354259290876321) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (1578290167000000000 : Int) * (7513080184546425534391354259290876321 : Int) = (-7073896058949164849788174926000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS00.s1) = N3.frac (-7073896058949164849788174926000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-7073896058949164849788174926000000000 : Int) * 1 - (0 : Int) * 7513080184546425534391354259290876321) * (7513080184546425534391354259290876321 : Int) = (-7073896058949164849788174926000000000 : Int) * 7513080184546425534391354259290876321 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS00.s1) - q11LiteralS005G027082FS00.s0) = N3.frac (-7073896058949164849788174926000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (1578290167000000000 : Int) * (2740999851248887889 : Int) = (1578290167000000000 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) = N3.frac (1578290167000000000) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-2240999851248887889 : Int) * 1 < (0 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge70 : q11LiteralS005G027082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3013761208180438589344122404864 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-2240999851248887889 : Int) * (470844197229 : Int) * (3013761208180438589344122404864 : Int) = (-1055161775951591031175225459581 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-1055161775951591031175225459581) (3013761208180438589344122404864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3013761208180438589344122404864 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3013761208180438589344122404864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 3013761208180438589344122404864 + (-1055161775951591031175225459581 : Int) * 1) * (3013761208180438589344122404864 : Int) = (-1055161775951591031175225459581 : Int) * 1 * 3013761208180438589344122404864 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS00.v.lo + (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-1055161775951591031175225459581) (3013761208180438589344122404864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (3013761208180438589344122404864 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-2240999851248887889 : Int) * (470844197227 : Int) * (3013761208180438589344122404864 : Int) = (-1055161775947109031472727683803 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-1055161775947109031472727683803) (3013761208180438589344122404864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (3013761208180438589344122404864 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (3013761208180438589344122404864 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 3013761208180438589344122404864 + (-1055161775947109031472727683803 : Int) * 1) * (3013761208180438589344122404864 : Int) = (-1055161775947109031472727683803 : Int) * 1 * 3013761208180438589344122404864 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS00.v.hi + (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-1055161775947109031472727683803) (3013761208180438589344122404864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 2740999851248887889 ≤ (1578290167000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1578290167000000000 : Int) * (470844197227 : Int) * (5886252359727419119812739072 : Int) = (1451423372406997591619140625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (1451423372406997591619140625) (5886252359727419119812739072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 5886252359727419119812739072 + (1451423372406997591619140625 : Int) * 1) * (5886252359727419119812739072 : Int) = (1451423372406997591619140625 : Int) * 1 * 5886252359727419119812739072 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (1451423372406997591619140625) (5886252359727419119812739072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1578290167000000000 : Int) * (470844197229 : Int) * (5886252359727419119812739072 : Int) = (1451423372413162787583984375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (1451423372413162787583984375) (5886252359727419119812739072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 5886252359727419119812739072 + (1451423372413162787583984375 : Int) * 1) * (5886252359727419119812739072 : Int) = (1451423372413162787583984375 : Int) * 1 * 5886252359727419119812739072 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (1451423372413162787583984375) (5886252359727419119812739072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3013761208180438589344122404864 : Nat) := by decide +kernel
  have hInt116 : (-384955065018 : Int) * 3013761208180438589344122404864 ≤ (-1055161775951591031175225459581 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1055161775951591031175225459581 : Int) * 1099511627776 < ((-384955065018 : Int) + 1) * 3013761208180438589344122404864 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS00.v.lo + (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-384955065018) 1099511627776 := root129_rdn_cert (-384955065018 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (3013761208180438589344122404864 : Nat) := by decide +kernel
  have hInt120 : ((-384955065016 : Int) - 1) * 3013761208180438589344122404864 < (-1055161775947109031472727683803 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1055161775947109031472727683803 : Int) * 1099511627776 ≤ (-384955065016 : Int) * 3013761208180438589344122404864 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS00.v.hi + (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-384955065016) 1099511627776 := root129_rup_cert (-384955065016 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (5886252359727419119812739072 : Nat) := by decide +kernel
  have hInt124 : (271115945640 : Int) * 5886252359727419119812739072 ≤ (1451423372406997591619140625 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1451423372406997591619140625 : Int) * 1099511627776 < ((271115945640 : Int) + 1) * 5886252359727419119812739072 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (271115945640) 1099511627776 := root129_rdn_cert (271115945640 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (5886252359727419119812739072 : Nat) := by decide +kernel
  have hInt128 : ((271115945642 : Int) - 1) * 5886252359727419119812739072 < (1451423372413162787583984375 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1451423372413162787583984375 : Int) * 1099511627776 ≤ (271115945642 : Int) * 5886252359727419119812739072 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (271115945642) 1099511627776 := root129_rup_cert (271115945642 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-2240999851248887889 : Int) * 2740999851248887889 = (-2240999851248887889 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS00.c1 = q11LiteralS005G027082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (2531080482048649756391354259290876321 : Int) * 7513080184546425534391354259290876321 = (2531080482048649756391354259290876321 : Int) * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS00.c1) - q11LiteralS005G027082FS00.c0) = q11LiteralS005G027082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1578290167000000000 : Int) * 2740999851248887889 = (1578290167000000000 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS00.s1 = q11LiteralS005G027082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-7073896058949164849788174926000000000 : Int) * 7513080184546425534391354259290876321 = (-7073896058949164849788174926000000000 : Int) * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS00.s1) - q11LiteralS005G027082FS00.s0) = q11LiteralS005G027082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-384955065018 : Int) * 549755813888 = (-192477532509 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS00.v.lo + (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G027082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-384955065016 : Int) * 137438953472 = (-48119383127 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS00.v.hi + (q11LiteralS005G027082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G027082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (271115945640 : Int) * 137438953472 = (33889493205 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G027082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (271115945642 : Int) * 549755813888 = (135557972821 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G027082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G027082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G027082FS02 : FS := ⟨((2531080482048649756391354259290876321 : Rat) / 7513080184546425534391354259290876321), ((5492509608449531678392306492654075021533506984506223631 : Rat) / 20593351668262719559368787674154868422966493015493776369), ((-7073896058949164849788174926000000000 : Rat) / 7513080184546425534391354259290876321), ((19847379452558176628206434419757075470742306821000000000 : Rat) / 20593351668262719559368787674154868422966493015493776369), ⟨((-328585462983 : Rat) / 1099511627776), ((-328585462979 : Rat) / 1099511627776)⟩, ⟨((-2748063865 : Rat) / 68719476736), ((-43969021835 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G027082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 2 = q11LiteralS005G027082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 1 q11LiteralS005G027082FS01 q11LiteralS005G027082FS02
    q11LiteralS005G027082FS01_exact ?_
  have hBridge1 : q11LiteralS005G027082FS02.c0 = N3.frac (2531080482048649756391354259290876321) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS02.c1 = N3.frac (5492509608449531678392306492654075021533506984506223631) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS02.s0 = N3.frac (-7073896058949164849788174926000000000) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS02.s1 = N3.frac (19847379452558176628206434419757075470742306821000000000) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS02.v.lo = N3.frac (-328585462983) (1099511627776) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS02.v.hi = N3.frac (-328585462979) (1099511627776) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS02.d.lo = N3.frac (-2748063865) (68719476736) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS02.d.hi = N3.frac (-43969021835) (1099511627776) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS01.c0 = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS01.c1 = N3.frac (2531080482048649756391354259290876321) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS01.s0 = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS01.s1 = N3.frac (-7073896058949164849788174926000000000) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS01.v.lo = N3.frac (-192477532509) (549755813888) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS01.v.hi = N3.frac (-48119383127) (137438953472) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS01.d.lo = N3.frac (33889493205) (137438953472) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS01.d.hi = N3.frac (135557972821) (549755813888) := by simp only [q11LiteralS005G027082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (2531080482048649756391354259290876321 : Int) * (20593351668262719559368787674154868422966493015493776369 : Int) = (-11344301967539975113780804051855355240932986030987552738 : Int) * 2740999851248887889 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS01.c1) = N3.frac (-11344301967539975113780804051855355240932986030987552738) (20593351668262719559368787674154868422966493015493776369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-11344301967539975113780804051855355240932986030987552738 : Int) * 2740999851248887889 - (-2240999851248887889 : Int) * 20593351668262719559368787674154868422966493015493776369) * (20593351668262719559368787674154868422966493015493776369 : Int) = (5492509608449531678392306492654075021533506984506223631 : Int) * 20593351668262719559368787674154868422966493015493776369 * 2740999851248887889 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS01.c1) - q11LiteralS005G027082FS01.c0) = N3.frac (5492509608449531678392306492654075021533506984506223631) (20593351668262719559368787674154868422966493015493776369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (-7073896058949164849788174926000000000 : Int) * (20593351668262719559368787674154868422966493015493776369 : Int) = (31705200031710345404134029177009433960989742428000000000 : Int) * 2740999851248887889 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS01.s1) = N3.frac (31705200031710345404134029177009433960989742428000000000) (20593351668262719559368787674154868422966493015493776369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((31705200031710345404134029177009433960989742428000000000 : Int) * 2740999851248887889 - (1578290167000000000 : Int) * 20593351668262719559368787674154868422966493015493776369) * (20593351668262719559368787674154868422966493015493776369 : Int) = (19847379452558176628206434419757075470742306821000000000 : Int) * 20593351668262719559368787674154868422966493015493776369 * 2740999851248887889 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS01.s1) - q11LiteralS005G027082FS01.s0) = N3.frac (19847379452558176628206434419757075470742306821000000000) (20593351668262719559368787674154868422966493015493776369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-7073896058949164849788174926000000000 : Int) * (7513080184546425534391354259290876321 : Int) = (-14147792117898329699576349852000000000 : Int) * 1 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) = N3.frac (-14147792117898329699576349852000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (7513080184546425534391354259290876321 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 7513080184546425534391354259290876321 ≤ (2531080482048649756391354259290876321 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G027082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1032589877915281352445126073881747774396025536512 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2531080482048649756391354259290876321 : Int) * (20915442193 : Int) * (1032589877915281352445126073881747774396025536512 : Int) = (52938667508119108193506902295182656864188011953 : Int) * 7513080184546425534391354259290876321 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (52938667508119108193506902295182656864188011953) (1032589877915281352445126073881747774396025536512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1032589877915281352445126073881747774396025536512 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4130359511661125409780504295526991097584102146048 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-192477532509 : Int) * 1032589877915281352445126073881747774396025536512 + (52938667508119108193506902295182656864188011953 : Int) * 549755813888) * (4130359511661125409780504295526991097584102146048 : Int) = (-1234344465431281907441531977790464634905623771577 : Int) * 549755813888 * 1032589877915281352445126073881747774396025536512 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS01.v.lo + (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-1234344465431281907441531977790464634905623771577) (4130359511661125409780504295526991097584102146048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (8260719023322250819561008591053982195168204292096 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (2531080482048649756391354259290876321 : Int) * (167323537545 : Int) * (8260719023322250819561008591053982195168204292096 : Int) = (423509340067483946030103868117852609172794971945 : Int) * 7513080184546425534391354259290876321 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (423509340067483946030103868117852609172794971945) (8260719023322250819561008591053982195168204292096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (8260719023322250819561008591053982195168204292096 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (8260719023322250819561008591053982195168204292096 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-48119383127 : Int) * 8260719023322250819561008591053982195168204292096 + (423509340067483946030103868117852609172794971945 : Int) * 137438953472) * (8260719023322250819561008591053982195168204292096 : Int) = (-2468688930845006574031922454755755207033374914191 : Int) * 137438953472 * 8260719023322250819561008591053982195168204292096 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS01.v.hi + (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-2468688930845006574031922454755755207033374914191) (8260719023322250819561008591053982195168204292096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (7513080184546425534391354259290876321 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-14147792117898329699576349852000000000 : Int) * 1 < (0 : Int) * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (4033554210606567782988773726100577243734474752 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-14147792117898329699576349852000000000 : Int) * (167323537545 : Int) * (4033554210606567782988773726100577243734474752 : Int) = (-1155888000790046990224537082546473238935546875 : Int) * 7513080184546425534391354259290876321 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-1155888000790046990224537082546473238935546875) (4033554210606567782988773726100577243734474752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (4033554210606567782988773726100577243734474752 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1032589877915281352445126073881747774396025536512 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((33889493205 : Int) * 4033554210606567782988773726100577243734474752 + (-1155888000790046990224537082546473238935546875 : Int) * 137438953472) * (1032589877915281352445126073881747774396025536512 : Int) = (-41292848339445795342687199150911187968475101195 : Int) * 137438953472 * 4033554210606567782988773726100577243734474752 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-41292848339445795342687199150911187968475101195) (1032589877915281352445126073881747774396025536512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (504194276325820972873596715762572155466809344 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-14147792117898329699576349852000000000 : Int) * (20915442193 : Int) * (504194276325820972873596715762572155466809344 : Int) = (-144486000097892361075558692343481496794921875 : Int) * 7513080184546425534391354259290876321 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-144486000097892361075558692343481496794921875) (504194276325820972873596715762572155466809344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (504194276325820972873596715762572155466809344 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (4130359511661125409780504295526991097584102146048 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((135557972821 : Int) * 504194276325820972873596715762572155466809344 + (-144486000097892361075558692343481496794921875 : Int) * 549755813888) * (4130359511661125409780504295526991097584102146048 : Int) = (-165171393343196205127253206219465222688609528459 : Int) * 549755813888 * 504194276325820972873596715762572155466809344 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-165171393343196205127253206219465222688609528459) (4130359511661125409780504295526991097584102146048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (4130359511661125409780504295526991097584102146048 : Nat) := by decide +kernel
  have hInt116 : (-328585462983 : Int) * 4130359511661125409780504295526991097584102146048 ≤ (-1234344465431281907441531977790464634905623771577 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1234344465431281907441531977790464634905623771577 : Int) * 1099511627776 < ((-328585462983 : Int) + 1) * 4130359511661125409780504295526991097584102146048 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS01.v.lo + (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-328585462983) 1099511627776 := root129_rdn_cert (-328585462983 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (8260719023322250819561008591053982195168204292096 : Nat) := by decide +kernel
  have hInt120 : ((-328585462979 : Int) - 1) * 8260719023322250819561008591053982195168204292096 < (-2468688930845006574031922454755755207033374914191 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-2468688930845006574031922454755755207033374914191 : Int) * 1099511627776 ≤ (-328585462979 : Int) * 8260719023322250819561008591053982195168204292096 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS01.v.hi + (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-328585462979) 1099511627776 := root129_rup_cert (-328585462979 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1032589877915281352445126073881747774396025536512 : Nat) := by decide +kernel
  have hInt124 : (-43969021840 : Int) * 1032589877915281352445126073881747774396025536512 ≤ (-41292848339445795342687199150911187968475101195 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-41292848339445795342687199150911187968475101195 : Int) * 1099511627776 < ((-43969021840 : Int) + 1) * 1032589877915281352445126073881747774396025536512 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-43969021840) 1099511627776 := root129_rdn_cert (-43969021840 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (4130359511661125409780504295526991097584102146048 : Nat) := by decide +kernel
  have hInt128 : ((-43969021835 : Int) - 1) * 4130359511661125409780504295526991097584102146048 < (-165171393343196205127253206219465222688609528459 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-165171393343196205127253206219465222688609528459 : Int) * 1099511627776 ≤ (-43969021835 : Int) * 4130359511661125409780504295526991097584102146048 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-43969021835) 1099511627776 := root129_rup_cert (-43969021835 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (2531080482048649756391354259290876321 : Int) * 7513080184546425534391354259290876321 = (2531080482048649756391354259290876321 : Int) * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS01.c1 = q11LiteralS005G027082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (5492509608449531678392306492654075021533506984506223631 : Int) * 20593351668262719559368787674154868422966493015493776369 = (5492509608449531678392306492654075021533506984506223631 : Int) * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS01.c1) - q11LiteralS005G027082FS01.c0) = q11LiteralS005G027082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-7073896058949164849788174926000000000 : Int) * 7513080184546425534391354259290876321 = (-7073896058949164849788174926000000000 : Int) * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS01.s1 = q11LiteralS005G027082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (19847379452558176628206434419757075470742306821000000000 : Int) * 20593351668262719559368787674154868422966493015493776369 = (19847379452558176628206434419757075470742306821000000000 : Int) * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS01.s1) - q11LiteralS005G027082FS01.s0) = q11LiteralS005G027082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-328585462983 : Int) * 1099511627776 = (-328585462983 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS01.v.lo + (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G027082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-328585462979 : Int) * 1099511627776 = (-328585462979 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS01.v.hi + (q11LiteralS005G027082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G027082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-43969021840 : Int) * 68719476736 = (-2748063865 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G027082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-43969021835 : Int) * 1099511627776 = (-43969021835 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G027082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G027082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G027082FS03 : FS := ⟨((5492509608449531678392306492654075021533506984506223631 : Rat) / 20593351668262719559368787674154868422966493015493776369), ((-43633637046208901121803589562890745538746556729624339668784188687881504959 : Rat) / 56446373859424151565233169237439438634985387394325871283215811312118495041), ((19847379452558176628206434419757075470742306821000000000 : Rat) / 20593351668262719559368787674154868422966493015493776369), ((-35809200493694191803009898456794130566112895517312023571558654492000000000 : Rat) / 56446373859424151565233169237439438634985387394325871283215811312118495041), ⟨((-38921271171 : Rat) / 137438953472), ((-155685084681 : Rat) / 549755813888)⟩, ⟨((142655211417 : Rat) / 1099511627776), ((71327605713 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G027082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 3 = q11LiteralS005G027082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 2 q11LiteralS005G027082FS02 q11LiteralS005G027082FS03
    q11LiteralS005G027082FS02_exact ?_
  have hBridge1 : q11LiteralS005G027082FS03.c0 = N3.frac (5492509608449531678392306492654075021533506984506223631) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS03.c1 = N3.frac (-43633637046208901121803589562890745538746556729624339668784188687881504959) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS03.s0 = N3.frac (19847379452558176628206434419757075470742306821000000000) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS03.s1 = N3.frac (-35809200493694191803009898456794130566112895517312023571558654492000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS03.v.lo = N3.frac (-38921271171) (137438953472) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS03.v.hi = N3.frac (-155685084681) (549755813888) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS03.d.lo = N3.frac (142655211417) (1099511627776) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS03.d.hi = N3.frac (71327605713) (549755813888) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS02.c0 = N3.frac (2531080482048649756391354259290876321) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS02.c1 = N3.frac (5492509608449531678392306492654075021533506984506223631) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS02.s0 = N3.frac (-7073896058949164849788174926000000000) (7513080184546425534391354259290876321) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS02.s1 = N3.frac (19847379452558176628206434419757075470742306821000000000) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS02.v.lo = N3.frac (-328585462983) (1099511627776) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS02.v.hi = N3.frac (-328585462979) (1099511627776) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS02.d.lo = N3.frac (-2748063865) (68719476736) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS02.d.hi = N3.frac (-43969021835) (1099511627776) := by simp only [q11LiteralS005G027082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (5492509608449531678392306492654075021533506984506223631 : Int) * (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) = (-24617426431036975908112318544115605589194155366286021123568377375763009918 : Int) * 2740999851248887889 * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS02.c1) = N3.frac (-24617426431036975908112318544115605589194155366286021123568377375763009918) (56446373859424151565233169237439438634985387394325871283215811312118495041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-24617426431036975908112318544115605589194155366286021123568377375763009918 : Int) * 7513080184546425534391354259290876321 - (2531080482048649756391354259290876321 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041) * (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) = (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS02.c1) - q11LiteralS005G027082FS02.c0) = N3.frac (-43633637046208901121803589562890745538746556729624339668784188687881504959) (56446373859424151565233169237439438634985387394325871283215811312118495041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (19847379452558176628206434419757075470742306821000000000 : Int) * (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) = (-88955948801726215533542964325200629810159085703968035357337981738000000000 : Int) * 2740999851248887889 * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS02.s1) = N3.frac (-88955948801726215533542964325200629810159085703968035357337981738000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-88955948801726215533542964325200629810159085703968035357337981738000000000 : Int) * 7513080184546425534391354259290876321 - (-7073896058949164849788174926000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041) * (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) = (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS02.s1) - q11LiteralS005G027082FS02.s0) = N3.frac (-35809200493694191803009898456794130566112895517312023571558654492000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (19847379452558176628206434419757075470742306821000000000 : Int) * (20593351668262719559368787674154868422966493015493776369 : Int) = (59542138357674529884619303259271226412226920463000000000 : Int) * 1 * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) = N3.frac (59542138357674529884619303259271226412226920463000000000) (20593351668262719559368787674154868422966493015493776369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (20593351668262719559368787674154868422966493015493776369 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 20593351668262719559368787674154868422966493015493776369 ≤ (5492509608449531678392306492654075021533506984506223631 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G027082FS02.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (5660657403533786985184542301674436116212747699542924210969128206336 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5492509608449531678392306492654075021533506984506223631 : Int) * (16136548717 : Int) * (5660657403533786985184542301674436116212747699542924210969128206336 : Int) = (88630148875336462764212229956707884213548259503344441811328131427 : Int) * 20593351668262719559368787674154868422966493015493776369 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (88630148875336462764212229956707884213548259503344441811328131427) (5660657403533786985184542301674436116212747699542924210969128206336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (5660657403533786985184542301674436116212747699542924210969128206336 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (22642629614135147940738169206697744464850990798171696843876512825344 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-328585462983 : Int) * 5660657403533786985184542301674436116212747699542924210969128206336 + (88630148875336462764212229956707884213548259503344441811328131427 : Int) * 1099511627776) * (22642629614135147940738169206697744464850990798171696843876512825344 : Int) = (-6412155396786495282637033933324769647149699139778480533317617123019 : Int) * 1099511627776 * 5660657403533786985184542301674436116212747699542924210969128206336 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS02.v.lo + (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-6412155396786495282637033933324769647149699139778480533317617123019) (22642629614135147940738169206697744464850990798171696843876512825344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (22642629614135147940738169206697744464850990798171696843876512825344 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (5492509608449531678392306492654075021533506984506223631 : Int) * (64546194869 : Int) * (22642629614135147940738169206697744464850990798171696843876512825344 : Int) = (354520595506838360665298451505223843346847113034911274229818749339 : Int) * 20593351668262719559368787674154868422966493015493776369 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (354520595506838360665298451505223843346847113034911274229818749339) (22642629614135147940738169206697744464850990798171696843876512825344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (22642629614135147940738169206697744464850990798171696843876512825344 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2830328701766893492592271150837218058106373849771462105484564103168 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-328585462979 : Int) * 22642629614135147940738169206697744464850990798171696843876512825344 + (354520595506838360665298451505223843346847113034911274229818749339 : Int) * 1099511627776) * (2830328701766893492592271150837218058106373849771462105484564103168 : Int) = (-801519424587328670794441690426112773745053198883135131783891974239 : Int) * 1099511627776 * 22642629614135147940738169206697744464850990798171696843876512825344 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS02.v.hi + (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-801519424587328670794441690426112773745053198883135131783891974239) (2830328701766893492592271150837218058106373849771462105484564103168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (20593351668262719559368787674154868422966493015493776369 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 20593351668262719559368787674154868422966493015493776369 ≤ (59542138357674529884619303259271226412226920463000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (11055971491276927705438559182957883039478022850669773849549078528 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (59542138357674529884619303259271226412226920463000000000 : Int) * (16136548717 : Int) * (11055971491276927705438559182957883039478022850669773849549078528 : Int) = (1876571516255799652955530812581693411947728176777507218693359375 : Int) * 20593351668262719559368787674154868422966493015493776369 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (1876571516255799652955530812581693411947728176777507218693359375) (11055971491276927705438559182957883039478022850669773849549078528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (11055971491276927705438559182957883039478022850669773849549078528 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1415164350883446746296135575418609029053186924885731052742282051584 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-2748063865 : Int) * 11055971491276927705438559182957883039478022850669773849549078528 + (1876571516255799652955530812581693411947728176777507218693359375 : Int) * 68719476736) * (1415164350883446746296135575418609029053186924885731052742282051584 : Int) = (183609308501952108630577856394254368402325451065867592020710193815 : Int) * 68719476736 * 11055971491276927705438559182957883039478022850669773849549078528 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (183609308501952108630577856394254368402325451065867592020710193815) (1415164350883446746296135575418609029053186924885731052742282051584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (44223885965107710821754236731831532157912091402679095398196314112 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (59542138357674529884619303259271226412226920463000000000 : Int) * (64546194869 : Int) * (44223885965107710821754236731831532157912091402679095398196314112 : Int) = (7506286065139491850801956316507670724469176821196409578802734375 : Int) * 20593351668262719559368787674154868422966493015493776369 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (7506286065139491850801956316507670724469176821196409578802734375) (44223885965107710821754236731831532157912091402679095398196314112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (44223885965107710821754236731831532157912091402679095398196314112 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (22642629614135147940738169206697744464850990798171696843876512825344 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-43969021835 : Int) * 44223885965107710821754236731831532157912091402679095398196314112 + (7506286065139491850801956316507670724469176821196409578802734375 : Int) * 1099511627776) * (22642629614135147940738169206697744464850990798171696843876512825344 : Int) = (2937748936193742634788233829989533136067252785580940857871831982885 : Int) * 1099511627776 * 44223885965107710821754236731831532157912091402679095398196314112 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (2937748936193742634788233829989533136067252785580940857871831982885) (22642629614135147940738169206697744464850990798171696843876512825344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (22642629614135147940738169206697744464850990798171696843876512825344 : Nat) := by decide +kernel
  have hInt116 : (-311370169368 : Int) * 22642629614135147940738169206697744464850990798171696843876512825344 ≤ (-6412155396786495282637033933324769647149699139778480533317617123019 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-6412155396786495282637033933324769647149699139778480533317617123019 : Int) * 1099511627776 < ((-311370169368 : Int) + 1) * 22642629614135147940738169206697744464850990798171696843876512825344 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS02.v.lo + (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-311370169368) 1099511627776 := root129_rdn_cert (-311370169368 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2830328701766893492592271150837218058106373849771462105484564103168 : Nat) := by decide +kernel
  have hInt120 : ((-311370169362 : Int) - 1) * 2830328701766893492592271150837218058106373849771462105484564103168 < (-801519424587328670794441690426112773745053198883135131783891974239 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-801519424587328670794441690426112773745053198883135131783891974239 : Int) * 1099511627776 ≤ (-311370169362 : Int) * 2830328701766893492592271150837218058106373849771462105484564103168 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS02.v.hi + (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-311370169362) 1099511627776 := root129_rup_cert (-311370169362 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1415164350883446746296135575418609029053186924885731052742282051584 : Nat) := by decide +kernel
  have hInt124 : (142655211417 : Int) * 1415164350883446746296135575418609029053186924885731052742282051584 ≤ (183609308501952108630577856394254368402325451065867592020710193815 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (183609308501952108630577856394254368402325451065867592020710193815 : Int) * 1099511627776 < ((142655211417 : Int) + 1) * 1415164350883446746296135575418609029053186924885731052742282051584 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (142655211417) 1099511627776 := root129_rdn_cert (142655211417 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (22642629614135147940738169206697744464850990798171696843876512825344 : Nat) := by decide +kernel
  have hInt128 : ((142655211426 : Int) - 1) * 22642629614135147940738169206697744464850990798171696843876512825344 < (2937748936193742634788233829989533136067252785580940857871831982885 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (2937748936193742634788233829989533136067252785580940857871831982885 : Int) * 1099511627776 ≤ (142655211426 : Int) * 22642629614135147940738169206697744464850990798171696843876512825344 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (142655211426) 1099511627776 := root129_rup_cert (142655211426 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (5492509608449531678392306492654075021533506984506223631 : Int) * 20593351668262719559368787674154868422966493015493776369 = (5492509608449531678392306492654075021533506984506223631 : Int) * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS02.c1 = q11LiteralS005G027082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 = (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS02.c1) - q11LiteralS005G027082FS02.c0) = q11LiteralS005G027082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (19847379452558176628206434419757075470742306821000000000 : Int) * 20593351668262719559368787674154868422966493015493776369 = (19847379452558176628206434419757075470742306821000000000 : Int) * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS02.s1 = q11LiteralS005G027082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 = (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS02.s1) - q11LiteralS005G027082FS02.s0) = q11LiteralS005G027082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-311370169368 : Int) * 137438953472 = (-38921271171 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS02.v.lo + (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G027082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-311370169362 : Int) * 549755813888 = (-155685084681 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS02.v.hi + (q11LiteralS005G027082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G027082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (142655211417 : Int) * 1099511627776 = (142655211417 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G027082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (142655211426 : Int) * 549755813888 = (71327605713 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G027082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G027082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G027082FS04 : FS := ⟨((-43633637046208901121803589562890745538746556729624339668784188687881504959 : Rat) / 56446373859424151565233169237439438634985387394325871283215811312118495041), ((154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Rat) / 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449), ((-35809200493694191803009898456794130566112895517312023571558654492000000000 : Rat) / 56446373859424151565233169237439438634985387394325871283215811312118495041), ((11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Rat) / 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449), ⟨((-324165002769 : Rat) / 1099511627776), ((-162082501381 : Rat) / 549755813888)⟩, ⟨((100653417795 : Rat) / 1099511627776), ((6290838613 : Rat) / 68719476736)⟩⟩
theorem q11LiteralS005G027082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 4 = q11LiteralS005G027082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 3 q11LiteralS005G027082FS03 q11LiteralS005G027082FS04
    q11LiteralS005G027082FS03_exact ?_
  have hBridge1 : q11LiteralS005G027082FS04.c0 = N3.frac (-43633637046208901121803589562890745538746556729624339668784188687881504959) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS04.c1 = N3.frac (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS04.s0 = N3.frac (-35809200493694191803009898456794130566112895517312023571558654492000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS04.s1 = N3.frac (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS04.v.lo = N3.frac (-324165002769) (1099511627776) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS04.v.hi = N3.frac (-162082501381) (549755813888) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS04.d.lo = N3.frac (100653417795) (1099511627776) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS04.d.hi = N3.frac (6290838613) (68719476736) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS03.c0 = N3.frac (5492509608449531678392306492654075021533506984506223631) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS03.c1 = N3.frac (-43633637046208901121803589562890745538746556729624339668784188687881504959) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS03.s0 = N3.frac (19847379452558176628206434419757075470742306821000000000) (20593351668262719559368787674154868422966493015493776369) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS03.s1 = N3.frac (-35809200493694191803009898456794130566112895517312023571558654492000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS03.v.lo = N3.frac (-38921271171) (137438953472) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS03.v.hi = N3.frac (-155685084681) (549755813888) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS03.d.lo = N3.frac (142655211417) (1099511627776) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS03.d.hi = N3.frac (71327605713) (549755813888) := by simp only [q11LiteralS005G027082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) = (195565948260004222685317411829837486321080517505251981388347403727761988075758537520777083102 : Int) * 2740999851248887889 * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS03.c1) = N3.frac (195565948260004222685317411829837486321080517505251981388347403727761988075758537520777083102) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((195565948260004222685317411829837486321080517505251981388347403727761988075758537520777083102 : Int) * 20593351668262719559368787674154868422966493015493776369 - (5492509608449531678392306492654075021533506984506223631 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) * (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) = (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS03.c1) - q11LiteralS005G027082FS03.c0) = N3.frac (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) = (160496825959420573175527818005226028018698786735330052490705570110751909296388494776000000000 : Int) * 2740999851248887889 * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS03.s1) = N3.frac (160496825959420573175527818005226028018698786735330052490705570110751909296388494776000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20593351668262719559368787674154868422966493015493776369 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((160496825959420573175527818005226028018698786735330052490705570110751909296388494776000000000 : Int) * 20593351668262719559368787674154868422966493015493776369 - (19847379452558176628206434419757075470742306821000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) * (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) = (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 * 20593351668262719559368787674154868422966493015493776369 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS03.s1) - q11LiteralS005G027082FS03.s0) = N3.frac (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) = (-143236801974776767212039593827176522264451582069248094286234617968000000000 : Int) * 1 * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) = N3.frac (-143236801974776767212039593827176522264451582069248094286234617968000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 1 < (0 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge70 : q11LiteralS005G027082FS03.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * (16551953917 : Int) * (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) = (-722221949619953730923302618370149793463106344931168298919270934580047366437974974403 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-722221949619953730923302618370149793463106344931168298919270934580047366437974974403) (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-38921271171 : Int) * 62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 + (-722221949619953730923302618370149793463106344931168298919270934580047366437974974403 : Int) * 137438953472) * (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) = (-18297938938438299626739656824243075207881349148107507042558345598529913478239413078491 : Int) * 137438953472 * 62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS03.v.lo + (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-18297938938438299626739656824243075207881349148107507042558345598529913478239413078491) (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (15515861101057026071374315039311081453943111698977297480199517650921970219381323464704 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * (4137988479 : Int) * (15515861101057026071374315039311081453943111698977297480199517650921970219381323464704 : Int) = (-180555487394080023469273429312086550975053899848105435547411648727815794437523367361 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-180555487394080023469273429312086550975053899848105435547411648727815794437523367361) (15515861101057026071374315039311081453943111698977297480199517650921970219381323464704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (15515861101057026071374315039311081453943111698977297480199517650921970219381323464704 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-155685084681 : Int) * 15515861101057026071374315039311081453943111698977297480199517650921970219381323464704 + (-180555487394080023469273429312086550975053899848105435547411648727815794437523367361 : Int) * 549755813888) * (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 : Int) = (-9148969469027993873268451506864936301446910885379424080731383015580917210839410301643 : Int) * 549755813888 * 15515861101057026071374315039311081453943111698977297480199517650921970219381323464704 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS03.v.hi + (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-9148969469027993873268451506864936301446910885379424080731383015580917210839410301643) (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-143236801974776767212039593827176522264451582069248094286234617968000000000 : Int) * 1 < (0 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (7576104053250501011413239765288613991183160009266258535253670727989243271182286848 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-143236801974776767212039593827176522264451582069248094286234617968000000000 : Int) * (16551953917 : Int) * (7576104053250501011413239765288613991183160009266258535253670727989243271182286848 : Int) = (-289410271668085894440419424390481379241397347862297114192605762213920432208984375 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-289410271668085894440419424390481379241397347862297114192605762213920432208984375) (7576104053250501011413239765288613991183160009266258535253670727989243271182286848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (7576104053250501011413239765288613991183160009266258535253670727989243271182286848 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((142655211417 : Int) * 7576104053250501011413239765288613991183160009266258535253670727989243271182286848 + (-289410271668085894440419424390481379241397347862297114192605762213920432208984375 : Int) * 1099511627776) * (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Int) = (5681520451134214932158273299861040331462111257755265954634054242311007903573721083097 : Int) * 1099511627776 * 7576104053250501011413239765288613991183160009266258535253670727989243271182286848 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (5681520451134214932158273299861040331462111257755265954634054242311007903573721083097) (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1894026013312625252853309941322153497795790002316564633813417681997310817795571712 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-143236801974776767212039593827176522264451582069248094286234617968000000000 : Int) * (4137988479 : Int) * (1894026013312625252853309941322153497795790002316564633813417681997310817795571712 : Int) = (-72352567912650233315464451824791988065135209699203075482073312676092576986328125 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-72352567912650233315464451824791988065135209699203075482073312676092576986328125) (1894026013312625252853309941322153497795790002316564633813417681997310817795571712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1894026013312625252853309941322153497795790002316564633813417681997310817795571712 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((71327605713 : Int) * 1894026013312625252853309941322153497795790002316564633813417681997310817795571712 + (-72352567912650233315464451824791988065135209699203075482073312676092576986328125 : Int) * 549755813888) * (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 : Int) = (2840760225892734549433933715580089224213121363867293011626117589073092411675393769233 : Int) * 549755813888 * 1894026013312625252853309941322153497795790002316564633813417681997310817795571712 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (2840760225892734549433933715580089224213121363867293011626117589073092411675393769233) (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Nat) := by decide +kernel
  have hInt116 : (-324165002769 : Int) * 62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 ≤ (-18297938938438299626739656824243075207881349148107507042558345598529913478239413078491 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-18297938938438299626739656824243075207881349148107507042558345598529913478239413078491 : Int) * 1099511627776 < ((-324165002769 : Int) + 1) * 62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS03.v.lo + (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-324165002769) 1099511627776 := root129_rdn_cert (-324165002769 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 : Nat) := by decide +kernel
  have hInt120 : ((-324165002762 : Int) - 1) * 31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 < (-9148969469027993873268451506864936301446910885379424080731383015580917210839410301643 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-9148969469027993873268451506864936301446910885379424080731383015580917210839410301643 : Int) * 1099511627776 ≤ (-324165002762 : Int) * 31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS03.v.hi + (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-324165002762) 1099511627776 := root129_rup_cert (-324165002762 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 : Nat) := by decide +kernel
  have hInt124 : (100653417795 : Int) * 62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 ≤ (5681520451134214932158273299861040331462111257755265954634054242311007903573721083097 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (5681520451134214932158273299861040331462111257755265954634054242311007903573721083097 : Int) * 1099511627776 < ((100653417795 : Int) + 1) * 62063444404228104285497260157244325815772446795909189920798070603687880877525293858816 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (100653417795) 1099511627776 := root129_rdn_cert (100653417795 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 : Nat) := by decide +kernel
  have hInt128 : ((100653417808 : Int) - 1) * 31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 < (2840760225892734549433933715580089224213121363867293011626117589073092411675393769233 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (2840760225892734549433933715580089224213121363867293011626117589073092411675393769233 : Int) * 1099511627776 ≤ (100653417808 : Int) * 31031722202114052142748630078622162907886223397954594960399035301843940438762646929408 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (100653417808) 1099511627776 := root129_rup_cert (100653417808 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 = (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS03.c1 = q11LiteralS005G027082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 = (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS03.c1) - q11LiteralS005G027082FS03.c0) = q11LiteralS005G027082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 = (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS03.s1 = q11LiteralS005G027082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 = (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS03.s1) - q11LiteralS005G027082FS03.s0) = q11LiteralS005G027082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-324165002769 : Int) * 1099511627776 = (-324165002769 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS03.v.lo + (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G027082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-324165002762 : Int) * 549755813888 = (-162082501381 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS03.v.hi + (q11LiteralS005G027082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G027082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (100653417795 : Int) * 1099511627776 = (100653417795 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G027082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (100653417808 : Int) * 68719476736 = (6290838613 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G027082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G027082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G027082FS05 : FS := ⟨((154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Rat) / 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449), ((-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Rat) / 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161), ((11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Rat) / 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449), ((218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Rat) / 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161), ⟨((-327945230469 : Rat) / 1099511627776), ((-81986307615 : Rat) / 274877906944)⟩, ⟨((99259186057 : Rat) / 1099511627776), ((99259186071 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G027082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 5 = q11LiteralS005G027082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 4 q11LiteralS005G027082FS04 q11LiteralS005G027082FS05
    q11LiteralS005G027082FS04_exact ?_
  have hBridge1 : q11LiteralS005G027082FS05.c0 = N3.frac (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS05.c1 = N3.frac (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS05.s0 = N3.frac (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS05.s1 = N3.frac (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS05.v.lo = N3.frac (-327945230469) (1099511627776) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS05.v.hi = N3.frac (-81986307615) (274877906944) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS05.d.lo = N3.frac (99259186057) (1099511627776) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS05.d.hi = N3.frac (99259186071) (1099511627776) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS04.c0 = N3.frac (-43633637046208901121803589562890745538746556729624339668784188687881504959) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS04.c1 = N3.frac (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS04.s0 = N3.frac (-35809200493694191803009898456794130566112895517312023571558654492000000000) (56446373859424151565233169237439438634985387394325871283215811312118495041) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS04.s1 = N3.frac (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS04.v.lo = N3.frac (-324165002769) (1099511627776) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS04.v.hi = N3.frac (-162082501381) (549755813888) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS04.d.lo = N3.frac (100653417795) (1099511627776) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS04.d.hi = N3.frac (6290838613) (68719476736) := by simp only [q11LiteralS005G027082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) = (-691573823206480999980322334106219800759406644310994141555325477148893373772637921119549734705070119654834351678 : Int) * 2740999851248887889 * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS04.c1) = N3.frac (-691573823206480999980322334106219800759406644310994141555325477148893373772637921119549734705070119654834351678) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-691573823206480999980322334106219800759406644310994141555325477148893373772637921119549734705070119654834351678 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 - (-43633637046208901121803589562890745538746556729624339668784188687881504959 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) * (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) = (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS04.c1) - q11LiteralS005G027082FS04.c0) = N3.frac (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) = (-51013549962184728694218216751971809226764317775373644542415144302230093000237719703284857705857709830000000000 : Int) * 2740999851248887889 * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS04.s1) = N3.frac (-51013549962184728694218216751971809226764317775373644542415144302230093000237719703284857705857709830000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (56446373859424151565233169237439438634985387394325871283215811312118495041 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-51013549962184728694218216751971809226764317775373644542415144302230093000237719703284857705857709830000000000 : Int) * 56446373859424151565233169237439438634985387394325871283215811312118495041 - (-35809200493694191803009898456794130566112895517312023571558654492000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) * (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) = (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 * 56446373859424151565233169237439438634985387394325871283215811312118495041 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS04.s1) - q11LiteralS005G027082FS04.s0) = N3.frac (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) = (56909363396159266596730171450993611151232926880956266711213316021099716551214046175000000000 : Int) * 1 * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) = N3.frac (56909363396159266596730171450993611151232926880956266711213316021099716551214046175000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 ≤ (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G027082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * (-3790498219 : Int) * (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 : Int) = (-584874948499059609522687449986139503213509819267040956462920445155578722608014314689275104497072997669 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-584874948499059609522687449986139503213509819267040956462920445155578722608014314689275104497072997669) (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-324165002769 : Int) * 170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 + (-584874948499059609522687449986139503213509819267040956462920445155578722608014314689275104497072997669 : Int) * 1099511627776) * (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 : Int) = (-25369761428462494561515927719138118464417783972544996840119266706989070154559184849293364167550643221475 : Int) * 1099511627776 * 170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS04.v.lo + (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-25369761428462494561515927719138118464417783972544996840119266706989070154559184849293364167550643221475) (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * (-1895249109 : Int) * (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 : Int) = (-292437474172379663182678125107889136780282212745345285651711254693770887747829670243697917868342228059 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-292437474172379663182678125107889136780282212745345285651711254693770887747829670243697917868342228059) (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (5316121621249464289949926471937631250857752450844010130307402045027608453863356625069894030282543071232 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-162082501381 : Int) * 85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 + (-292437474172379663182678125107889136780282212745345285651711254693770887747829670243697917868342228059 : Int) * 549755813888) * (5316121621249464289949926471937631250857752450844010130307402045027608453863356625069894030282543071232 : Int) = (-1585610089240239135106530601436940592021601845371359714746981817371249328186941600865953248364488052883 : Int) * 549755813888 * 85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS04.v.hi + (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-1585610089240239135106530601436940592021601845371359714746981817371249328186941600865953248364488052883) (5316121621249464289949926471937631250857752450844010130307402045027608453863356625069894030282543071232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 ≤ (56909363396159266596730171450993611151232926880956266711213316021099716551214046175000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (332257601328091518121870404496101953178609528177750633144212627814225528366459789066868376892658941952 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (56909363396159266596730171450993611151232926880956266711213316021099716551214046175000000000 : Int) * (-3790498219 : Int) * (332257601328091518121870404496101953178609528177750633144212627814225528366459789066868376892658941952 : Int) = (-421318048042120100537601379118273298533451072258636628878404417396606722673401688113518090478515625 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-421318048042120100537601379118273298533451072258636628878404417396606722673401688113518090478515625) (332257601328091518121870404496101953178609528177750633144212627814225528366459789066868376892658941952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (332257601328091518121870404496101953178609528177750633144212627814225528366459789066868376892658941952 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((100653417795 : Int) * 332257601328091518121870404496101953178609528177750633144212627814225528366459789066868376892658941952 + (-421318048042120100537601379118273298533451072258636628878404417396606722673401688113518090478515625 : Int) * 1099511627776) * (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 : Int) = (15357331870694991202077012828338351646487210651299456760519005574078628682158125805434899118411479699955 : Int) * 1099511627776 * 332257601328091518121870404496101953178609528177750633144212627814225528366459789066868376892658941952 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (15357331870694991202077012828338351646487210651299456760519005574078628682158125805434899118411479699955) (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (166128800664045759060935202248050976589304764088875316572106313907112764183229894533434188446329470976 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (56909363396159266596730171450993611151232926880956266711213316021099716551214046175000000000 : Int) * (-1895249109 : Int) * (166128800664045759060935202248050976589304764088875316572106313907112764183229894533434188446329470976 : Int) = (-210659023965484500077238905773267341209114587739442409282018354488134107409845652112214078271484375 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-210659023965484500077238905773267341209114587739442409282018354488134107409845652112214078271484375) (166128800664045759060935202248050976589304764088875316572106313907112764183229894533434188446329470976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (166128800664045759060935202248050976589304764088875316572106313907112764183229894533434188446329470976 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (10632243242498928579899852943875262501715504901688020260614804090055216907726713250139788060565086142464 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((6290838613 : Int) * 166128800664045759060935202248050976589304764088875316572106313907112764183229894533434188446329470976 + (-210659023965484500077238905773267341209114587739442409282018354488134107409845652112214078271484375 : Int) * 68719476736) * (10632243242498928579899852943875262501715504901688020260614804090055216907726713250139788060565086142464 : Int) = (959833242047703381003252585422809558338885315444165618866810339962683188996116643845261416918839291237 : Int) * 68719476736 * 166128800664045759060935202248050976589304764088875316572106313907112764183229894533434188446329470976 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (959833242047703381003252585422809558338885315444165618866810339962683188996116643845261416918839291237) (10632243242498928579899852943875262501715504901688020260614804090055216907726713250139788060565086142464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 : Nat) := by decide +kernel
  have hInt116 : (-327945230469 : Int) * 85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 ≤ (-25369761428462494561515927719138118464417783972544996840119266706989070154559184849293364167550643221475 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-25369761428462494561515927719138118464417783972544996840119266706989070154559184849293364167550643221475 : Int) * 1099511627776 < ((-327945230469 : Int) + 1) * 85057945939991428639198823551002100013724039213504162084918432720441735261813706001118304484520689139712 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS04.v.lo + (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-327945230469) 1099511627776 := root129_rdn_cert (-327945230469 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (5316121621249464289949926471937631250857752450844010130307402045027608453863356625069894030282543071232 : Nat) := by decide +kernel
  have hInt120 : ((-327945230460 : Int) - 1) * 5316121621249464289949926471937631250857752450844010130307402045027608453863356625069894030282543071232 < (-1585610089240239135106530601436940592021601845371359714746981817371249328186941600865953248364488052883 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1585610089240239135106530601436940592021601845371359714746981817371249328186941600865953248364488052883 : Int) * 1099511627776 ≤ (-327945230460 : Int) * 5316121621249464289949926471937631250857752450844010130307402045027608453863356625069894030282543071232 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS04.v.hi + (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-327945230460) 1099511627776 := root129_rup_cert (-327945230460 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 : Nat) := by decide +kernel
  have hInt124 : (99259186057 : Int) * 170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 ≤ (15357331870694991202077012828338351646487210651299456760519005574078628682158125805434899118411479699955 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (15357331870694991202077012828338351646487210651299456760519005574078628682158125805434899118411479699955 : Int) * 1099511627776 < ((99259186057 : Int) + 1) * 170115891879982857278397647102004200027448078427008324169836865440883470523627412002236608969041378279424 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (99259186057) 1099511627776 := root129_rdn_cert (99259186057 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (10632243242498928579899852943875262501715504901688020260614804090055216907726713250139788060565086142464 : Nat) := by decide +kernel
  have hInt128 : ((99259186071 : Int) - 1) * 10632243242498928579899852943875262501715504901688020260614804090055216907726713250139788060565086142464 < (959833242047703381003252585422809558338885315444165618866810339962683188996116643845261416918839291237 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (959833242047703381003252585422809558338885315444165618866810339962683188996116643845261416918839291237 : Int) * 1099511627776 ≤ (99259186071 : Int) * 10632243242498928579899852943875262501715504901688020260614804090055216907726713250139788060565086142464 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (99259186071) 1099511627776 := root129_rup_cert (99259186071 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 = (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS04.c1 = q11LiteralS005G027082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 = (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS04.c1) - q11LiteralS005G027082FS04.c0) = q11LiteralS005G027082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 = (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS04.s1 = q11LiteralS005G027082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 = (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS04.s1) - q11LiteralS005G027082FS04.s0) = q11LiteralS005G027082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-327945230469 : Int) * 1099511627776 = (-327945230469 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS04.v.lo + (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G027082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-327945230460 : Int) * 274877906944 = (-81986307615 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS04.v.hi + (q11LiteralS005G027082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G027082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (99259186057 : Int) * 1099511627776 = (99259186057 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G027082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (99259186071 : Int) * 1099511627776 = (99259186071 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G027082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G027082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G027082FS06 : FS := ⟨((-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Rat) / 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161), ((471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Rat) / 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129), ((218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Rat) / 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161), ((-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Rat) / 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129), ⟨((-1252139949 : Rat) / 4294967296), ((-160273913467 : Rat) / 549755813888)⟩, ⟨((72656187805 : Rat) / 1099511627776), ((72656187823 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G027082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 6 = q11LiteralS005G027082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 5 q11LiteralS005G027082FS05 q11LiteralS005G027082FS06
    q11LiteralS005G027082FS05_exact ?_
  have hBridge1 : q11LiteralS005G027082FS06.c0 = N3.frac (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS06.c1 = N3.frac (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS06.s0 = N3.frac (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS06.s1 = N3.frac (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS06.v.lo = N3.frac (-1252139949) (4294967296) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS06.v.hi = N3.frac (-160273913467) (549755813888) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS06.d.lo = N3.frac (72656187805) (1099511627776) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS06.d.hi = N3.frac (72656187823) (1099511627776) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS05.c0 = N3.frac (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS05.c1 = N3.frac (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS05.s0 = N3.frac (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000) (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS05.s1 = N3.frac (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS05.v.lo = N3.frac (-327945230469) (1099511627776) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS05.v.hi = N3.frac (-81986307615) (274877906944) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS05.d.lo = N3.frac (99259186057) (1099511627776) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS05.d.hi = N3.frac (99259186071) (1099511627776) := by simp only [q11LiteralS005G027082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) = (1630331019222427991271400982119634043314131720701692723414741530614341922108645421260417175327094318918119134827948730411821027742 : Int) * 2740999851248887889 * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS05.c1) = N3.frac (1630331019222427991271400982119634043314131720701692723414741530614341922108645421260417175327094318918119134827948730411821027742) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1630331019222427991271400982119634043314131720701692723414741530614341922108645421260417175327094318918119134827948730411821027742 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 - (154300283157331199770361229652945393776350385159497935768036947112354974201879268760388541551 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) * (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) = (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS05.c1) - q11LiteralS005G027082FS05.c0) = N3.frac (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) = (-977182807044451685542567298154939218173148677937819461370859062930842393148548825895563004867963210740430947603244101356000000000 : Int) * 2740999851248887889 * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS05.s1) = N3.frac (-977182807044451685542567298154939218173148677937819461370859062930842393148548825895563004867963210740430947603244101356000000000) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-977182807044451685542567298154939218173148677937819461370859062930842393148548825895563004867963210740430947603244101356000000000 : Int) * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 - (11381872679231853319346034290198722230246585376191253342242663204219943310242809235000000000 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) * (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) = (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 * 154719502352220713217682393498766214204304631882231046047160694289126213810620731239611458449 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS05.s1) - q11LiteralS005G027082FS05.s0) = N3.frac (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) = (1308143068148635093276588070539719797830647906937268978449696406214083120977475177724174512258912244612000000000 : Int) * 1 * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) = N3.frac (1308143068148635093276588070539719797830647906937268978449696406214083120977475177724174512258912244612000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 1 < (0 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge70 : q11LiteralS005G027082FS05.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * (-8624410377 : Int) * (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) = (3137136254670215950673854635442783811944221989216054537791390190896459368859831689643491773257301513596892520413905281303 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (3137136254670215950673854635442783811944221989216054537791390190896459368859831689643491773257301513596892520413905281303) (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-327945230469 : Int) * 466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 + (3137136254670215950673854635442783811944221989216054537791390190896459368859831689643491773257301513596892520413905281303 : Int) * 1099511627776) * (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) = (-67969944174331912444983873083417888179862428933914351466378269496308821249014379473294154770989237046725539192028070640103 : Int) * 1099511627776 * 466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS05.v.lo + (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-67969944174331912444983873083417888179862428933914351466378269496308821249014379473294154770989237046725539192028070640103) (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * (-4312205189 : Int) * (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) = (1568568127516983380004386357320027567893998678683860177815727956367794794248695712980832195007566836597213790120661228571 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (1568568127516983380004386357320027567893998678683860177815727956367794794248695712980832195007566836597213790120661228571) (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-81986307615 : Int) * 233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 + (1568568127516983380004386357320027567893998678683860177815727956367794794248695712980832195007566836597213790120661228571 : Int) * 274877906944) * (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Int) = (-67969944172241649442119088837325650882799349063901581087282873099517061312633389553342816007612037550746679431337739343459 : Int) * 274877906944 * 233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS05.v.hi + (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-67969944172241649442119088837325650882799349063901581087282873099517061312633389553342816007612037550746679431337739343459) (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 ≤ (1308143068148635093276588070539719797830647906937268978449696406214083120977475177724174512258912244612000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (113839754477076393285645359113660344181248577122224469048361105775348392804585978894351930675453519131239989101425852416 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1308143068148635093276588070539719797830647906937268978449696406214083120977475177724174512258912244612000000000 : Int) * (-4312205189 : Int) * (113839754477076393285645359113660344181248577122224469048361105775348392804585978894351930675453519131239989101425852416 : Int) = (-2754385413293420347897852583006287960357104906018984563652104501147959511306827740967227803957239010113038911947265625 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 * 549755813888 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-2754385413293420347897852583006287960357104906018984563652104501147959511306827740967227803957239010113038911947265625) (113839754477076393285645359113660344181248577122224469048361105775348392804585978894351930675453519131239989101425852416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (113839754477076393285645359113660344181248577122224469048361105775348392804585978894351930675453519131239989101425852416 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((99259186057 : Int) * 113839754477076393285645359113660344181248577122224469048361105775348392804585978894351930675453519131239989101425852416 + (-2754385413293420347897852583006287960357104906018984563652104501147959511306827740967227803957239010113038911947265625 : Int) * 1099511627776) * (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) = (30812481720114519248584695660566027769645968354037638699447997755007125223012298626729264519932779893260764850303213923177 : Int) * 1099511627776 * 113839754477076393285645359113660344181248577122224469048361105775348392804585978894351930675453519131239989101425852416 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (30812481720114519248584695660566027769645968354037638699447997755007125223012298626729264519932779893260764850303213923177) (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (227679508954152786571290718227320688362497154244448938096722211550696785609171957788703861350907038262479978202851704832 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1308143068148635093276588070539719797830647906937268978449696406214083120977475177724174512258912244612000000000 : Int) * (-8624410377 : Int) * (227679508954152786571290718227320688362497154244448938096722211550696785609171957788703861350907038262479978202851704832 : Int) = (-5508770825948098963301254436873616901895987254503473078994995633912278199266935208019672806291345934162155829455078125 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-5508770825948098963301254436873616901895987254503473078994995633912278199266935208019672806291345934162155829455078125) (227679508954152786571290718227320688362497154244448938096722211550696785609171957788703861350907038262479978202851704832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (227679508954152786571290718227320688362497154244448938096722211550696785609171957788703861350907038262479978202851704832 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((99259186071 : Int) * 227679508954152786571290718227320688362497154244448938096722211550696785609171957788703861350907038262479978202851704832 + (-5508770825948098963301254436873616901895987254503473078994995633912278199266935208019672806291345934162155829455078125 : Int) * 1099511627776) * (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Int) = (30812481727359868177791675840711598705069397174783203180264175511725872200753257464393747335429391700302186257331373461431 : Int) * 1099511627776 * 227679508954152786571290718227320688362497154244448938096722211550696785609171957788703861350907038262479978202851704832 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (30812481727359868177791675840711598705069397174783203180264175511725872200753257464393747335429391700302186257331373461431) (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Nat) := by decide +kernel
  have hInt116 : (-320547826944 : Int) * 233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 ≤ (-67969944174331912444983873083417888179862428933914351466378269496308821249014379473294154770989237046725539192028070640103 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-67969944174331912444983873083417888179862428933914351466378269496308821249014379473294154770989237046725539192028070640103 : Int) * 1099511627776 < ((-320547826944 : Int) + 1) * 233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS05.v.lo + (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-320547826944) 1099511627776 := root129_rdn_cert (-320547826944 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 : Nat) := by decide +kernel
  have hInt120 : ((-320547826934 : Int) - 1) * 233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 < (-67969944172241649442119088837325650882799349063901581087282873099517061312633389553342816007612037550746679431337739343459 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-67969944172241649442119088837325650882799349063901581087282873099517061312633389553342816007612037550746679431337739343459 : Int) * 1099511627776 ≤ (-320547826934 : Int) * 233143817169052453449001695464776384883197085946315712611043544627913508463792084775632754023328807180779497679720145747968 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS05.v.hi + (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-320547826934) 1099511627776 := root129_rup_cert (-320547826934 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Nat) := by decide +kernel
  have hInt124 : (72656187805 : Int) * 466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 ≤ (30812481720114519248584695660566027769645968354037638699447997755007125223012298626729264519932779893260764850303213923177 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (30812481720114519248584695660566027769645968354037638699447997755007125223012298626729264519932779893260764850303213923177 : Int) * 1099511627776 < ((72656187805 : Int) + 1) * 466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (72656187805) 1099511627776 := root129_rdn_cert (72656187805 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 : Nat) := by decide +kernel
  have hInt128 : ((72656187823 : Int) - 1) * 466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 < (30812481727359868177791675840711598705069397174783203180264175511725872200753257464393747335429391700302186257331373461431 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (30812481727359868177791675840711598705069397174783203180264175511725872200753257464393747335429391700302186257331373461431 : Int) * 1099511627776 ≤ (72656187823 : Int) * 466287634338104906898003390929552769766394171892631425222087089255827016927584169551265508046657614361558995359440291495936 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (72656187823) 1099511627776 := root129_rup_cert (72656187823 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 = (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS05.c1 = q11LiteralS005G027082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 = (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS05.c1) - q11LiteralS005G027082FS05.c0) = q11LiteralS005G027082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 = (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS05.s1 = q11LiteralS005G027082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 = (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS05.s1) - q11LiteralS005G027082FS05.s0) = q11LiteralS005G027082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-320547826944 : Int) * 4294967296 = (-1252139949 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS05.v.lo + (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G027082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-320547826934 : Int) * 549755813888 = (-160273913467 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS05.v.hi + (q11LiteralS005G027082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G027082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (72656187805 : Int) * 1099511627776 = (72656187805 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G027082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (72656187823 : Int) * 1099511627776 = (72656187823 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G027082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G027082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G027082FS07 : FS := ⟨((471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Rat) / 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129), ((621595441882705487611964635787757188343440979239245177243215578599339606795088432562903532248570295752807389373864022273654365562541448658741591681 : Rat) / 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681), ((-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Rat) / 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129), ((3124971314513553918009729218960206339530777733365272266399477092944334457211497523338916408438961543679749755084630079188443954596131251656000000000 : Rat) / 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681), ⟨((-322971354507 : Rat) / 1099511627776), ((-2523213707 : Rat) / 8589934592)⟩, ⟨((13865990227 : Rat) / 137438953472), ((55463960921 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G027082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 7 = q11LiteralS005G027082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S 6 q11LiteralS005G027082FS06 q11LiteralS005G027082FS07
    q11LiteralS005G027082FS06_exact ?_
  have hBridge1 : q11LiteralS005G027082FS07.c0 = N3.frac (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G027082FS07.c1 = N3.frac (621595441882705487611964635787757188343440979239245177243215578599339606795088432562903532248570295752807389373864022273654365562541448658741591681) (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G027082FS07.s0 = N3.frac (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G027082FS07.s1 = N3.frac (3124971314513553918009729218960206339530777733365272266399477092944334457211497523338916408438961543679749755084630079188443954596131251656000000000) (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G027082FS07.v.lo = N3.frac (-322971354507) (1099511627776) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G027082FS07.v.hi = N3.frac (-2523213707) (8589934592) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G027082FS07.d.lo = N3.frac (13865990227) (137438953472) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G027082FS07.d.hi = N3.frac (55463960921) (549755813888) := by simp only [q11LiteralS005G027082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G027082FS06.c0 = N3.frac (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G027082FS06.c1 = N3.frac (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G027082FS06.s0 = N3.frac (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000) (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G027082FS06.s1 = N3.frac (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G027082FS06.v.lo = N3.frac (-1252139949) (4294967296) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G027082FS06.v.hi = N3.frac (-160273913467) (549755813888) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G027082FS06.d.lo = N3.frac (72656187805) (1099511627776) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G027082FS06.d.hi = N3.frac (72656187823) (1099511627776) := by simp only [q11LiteralS005G027082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-4481999702497775778 : Int) * (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) = (-2111293555844192482844517399079705161228430932961545523150738682601025326810657646743888250140800726155583897944413068335438463068917102682516816638 : Int) * 2740999851248887889 * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS06.c1) = N3.frac (-2111293555844192482844517399079705161228430932961545523150738682601025326810657646743888250140800726155583897944413068335438463068917102682516816638) (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-2111293555844192482844517399079705161228430932961545523150738682601025326810657646743888250140800726155583897944413068335438463068917102682516816638 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 - (-363750809334918079197271323843775368151665817840065721839130219637559736318172616757832159597535059827417175839 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) * (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) = (621595441882705487611964635787757188343440979239245177243215578599339606795088432562903532248570295752807389373864022273654365562541448658741591681 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS06.c1) - q11LiteralS005G027082FS06.c0) = N3.frac (621595441882705487611964635787757188343440979239245177243215578599339606795088432562903532248570295752807389373864022273654365562541448658741591681) (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-2240999851248887889 : Int) * (2740999851248887889 : Int) = (-4481999702497775778 : Int) * 1 * 2740999851248887889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G027082C) = N3.frac (-4481999702497775778) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-4481999702497775778 : Int) * (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) = (4763001941823433028179194076893433985519445283320197776753017395388872909479711829985521190297461012920900949139005541743776920543229690398000000000 : Int) * 2740999851248887889 * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS06.s1) = N3.frac (4763001941823433028179194076893433985519445283320197776753017395388872909479711829985521190297461012920900949139005541743776920543229690398000000000) (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4763001941823433028179194076893433985519445283320197776753017395388872909479711829985521190297461012920900949139005541743776920543229690398000000000 : Int) * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 - (218023844691439182212764678423286632971774651156211496408282734369013853496245862954029085376485374102000000000 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) * (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) = (3124971314513553918009729218960206339530777733365272266399477092944334457211497523338916408438961543679749755084630079188443954596131251656000000000 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 * 424086132932738934776355918920264930208208326705636341304932183680491122620500545555174092484464940172582824161 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS06.s1) - q11LiteralS005G027082FS06.s0) = N3.frac (3124971314513553918009729218960206339530777733365272266399477092944334457211497523338916408438961543679749755084630079188443954596131251656000000000) (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) = (-7438870103936731998432049629118210417580074247551290466685201390663524225962513261697291941142021074135093036046580080537000000000 : Int) * 1 * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) = N3.frac (-7438870103936731998432049629118210417580074247551290466685201390663524225962513261697291941142021074135093036046580080537000000000) (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 ≤ (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G027082FS06.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * (-5980455295 : Int) * (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) = (-2817156975336511663132732585827351975654200205078585341962976299142022949124444582550632925844360011343529113139550744359951297975992896945 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-2817156975336511663132732585827351975654200205078585341962976299142022949124444582550632925844360011343529113139550744359951297975992896945) (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-1252139949 : Int) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 + (-2817156975336511663132732585827351975654200205078585341962976299142022949124444582550632925844360011343529113139550744359951297975992896945 : Int) * 4294967296) * (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) = (-375428370717841768495138297266735936359630995633158076358030208135877867312154989298124843903009419918947393579077079207787492971704573356721 : Int) * 4294967296 * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 := by decide +kernel
  have hBridge80 : (q11LiteralS005G027082FS06.v.lo + (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-375428370717841768495138297266735936359630995633158076358030208135877867312154989298124843903009419918947393579077079207787492971704573356721) (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (639047168179970689203505504636892247854810933273115996557959261818916083049660026861125592123380185794646896776080015768864516738752081559552 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * (-2990227647 : Int) * (639047168179970689203505504636892247854810933273115996557959261818916083049660026861125592123380185794646896776080015768864516738752081559552 : Int) = (-1408578487432725521884776100278289639217386770031704701035916861594100320413880567978106816064462551080846156322497115989988466385041191537 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-1408578487432725521884776100278289639217386770031704701035916861594100320413880567978106816064462551080846156322497115989988466385041191537) (639047168179970689203505504636892247854810933273115996557959261818916083049660026861125592123380185794646896776080015768864516738752081559552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (639047168179970689203505504636892247854810933273115996557959261818916083049660026861125592123380185794646896776080015768864516738752081559552 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (159761792044992672300876376159223061963702733318278999139489815454729020762415006715281398030845046448661724194020003942216129184688020389888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-160273913467 : Int) * 639047168179970689203505504636892247854810933273115996557959261818916083049660026861125592123380185794646896776080015768864516738752081559552 + (-1408578487432725521884776100278289639217386770031704701035916861594100320413880567978106816064462551080846156322497115989988466385041191537 : Int) * 549755813888) * (159761792044992672300876376159223061963702733318278999139489815454729020762415006715281398030845046448661724194020003942216129184688020389888 : Int) = (-46928546338218313450365197715653529127116433413075432151920680903386765107454289637448787562531238840363751805155661987470282782319720997695 : Int) * 549755813888 * 639047168179970689203505504636892247854810933273115996557959261818916083049660026861125592123380185794646896776080015768864516738752081559552 := by decide +kernel
  have hBridge90 : (q11LiteralS005G027082FS06.v.hi + (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-46928546338218313450365197715653529127116433413075432151920680903386765107454289637448787562531238840363751805155661987470282782319720997695) (159761792044992672300876376159223061963702733318278999139489815454729020762415006715281398030845046448661724194020003942216129184688020389888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-7438870103936731998432049629118210417580074247551290466685201390663524225962513261697291941142021074135093036046580080537000000000 : Int) * 1 < (0 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge94 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1248139000351505252350596688743930171591427604049054680777264183240070474706367239963135922115976925380169720265781280798563509255375159296 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-7438870103936731998432049629118210417580074247551290466685201390663524225962513261697291941142021074135093036046580080537000000000 : Int) * (-2990227647 : Int) * (1248139000351505252350596688743930171591427604049054680777264183240070474706367239963135922115976925380169720265781280798563509255375159296 : Int) = (43445146576627694454181787991924548870725298537774591414081292273681480107280043634240993178580406580733187127546194016838328137576171875 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 * 549755813888 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (43445146576627694454181787991924548870725298537774591414081292273681480107280043634240993178580406580733187127546194016838328137576171875) (1248139000351505252350596688743930171591427604049054680777264183240070474706367239963135922115976925380169720265781280798563509255375159296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1248139000351505252350596688743930171591427604049054680777264183240070474706367239963135922115976925380169720265781280798563509255375159296 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((72656187805 : Int) * 1248139000351505252350596688743930171591427604049054680777264183240070474706367239963135922115976925380169720265781280798563509255375159296 + (43445146576627694454181787991924548870725298537774591414081292273681480107280043634240993178580406580733187127546194016838328137576171875 : Int) * 1099511627776) * (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) = (128944837905204628478054195909206952129284176339266252656967439862914038904571686219634233055681109035341004986835312810578656221042566456845 : Int) * 1099511627776 * 1248139000351505252350596688743930171591427604049054680777264183240070474706367239963135922115976925380169720265781280798563509255375159296 := by decide +kernel
  have hBridge104 : (q11LiteralS005G027082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (128944837905204628478054195909206952129284176339266252656967439862914038904571686219634233055681109035341004986835312810578656221042566456845) (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (2496278000703010504701193377487860343182855208098109361554528366480140949412734479926271844231953850760339440531562561597127018510750318592 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-7438870103936731998432049629118210417580074247551290466685201390663524225962513261697291941142021074135093036046580080537000000000 : Int) * (-5980455295 : Int) * (2496278000703010504701193377487860343182855208098109361554528366480140949412734479926271844231953850760339440531562561597127018510750318592 : Int) = (86890293167784432080115005668286694673322101797385265342911198740107494180699783022315020071413336484009384165512491619705132994951171875 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (86890293167784432080115005668286694673322101797385265342911198740107494180699783022315020071413336484009384165512491619705132994951171875) (2496278000703010504701193377487860343182855208098109361554528366480140949412734479926271844231953850760339440531562561597127018510750318592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (2496278000703010504701193377487860343182855208098109361554528366480140949412734479926271844231953850760339440531562561597127018510750318592 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((72656187823 : Int) * 2496278000703010504701193377487860343182855208098109361554528366480140949412734479926271844231953850760339440531562561597127018510750318592 + (86890293167784432080115005668286694673322101797385265342911198740107494180699783022315020071413336484009384165512491619705132994951171875 : Int) * 1099511627776) * (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Int) = (128944837933567059073127291188865476920266569751217324669511243328693103754838390199088969713657734692823002268177414078786697727873177207167 : Int) * 1099511627776 * 2496278000703010504701193377487860343182855208098109361554528366480140949412734479926271844231953850760339440531562561597127018510750318592 := by decide +kernel
  have hBridge114 : (q11LiteralS005G027082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (128944837933567059073127291188865476920266569751217324669511243328693103754838390199088969713657734692823002268177414078786697727873177207167) (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Nat) := by decide +kernel
  have hInt116 : (-322971354507 : Int) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 ≤ (-375428370717841768495138297266735936359630995633158076358030208135877867312154989298124843903009419918947393579077079207787492971704573356721 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-375428370717841768495138297266735936359630995633158076358030208135877867312154989298124843903009419918947393579077079207787492971704573356721 : Int) * 1099511627776 < ((-322971354507 : Int) + 1) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G027082FS06.v.lo + (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-322971354507) 1099511627776 := root129_rdn_cert (-322971354507 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (159761792044992672300876376159223061963702733318278999139489815454729020762415006715281398030845046448661724194020003942216129184688020389888 : Nat) := by decide +kernel
  have hInt120 : ((-322971354496 : Int) - 1) * 159761792044992672300876376159223061963702733318278999139489815454729020762415006715281398030845046448661724194020003942216129184688020389888 < (-46928546338218313450365197715653529127116433413075432151920680903386765107454289637448787562531238840363751805155661987470282782319720997695 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-46928546338218313450365197715653529127116433413075432151920680903386765107454289637448787562531238840363751805155661987470282782319720997695 : Int) * 1099511627776 ≤ (-322971354496 : Int) * 159761792044992672300876376159223061963702733318278999139489815454729020762415006715281398030845046448661724194020003942216129184688020389888 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G027082FS06.v.hi + (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-322971354496) 1099511627776 := root129_rup_cert (-322971354496 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Nat) := by decide +kernel
  have hInt124 : (110927921816 : Int) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 ≤ (128944837905204628478054195909206952129284176339266252656967439862914038904571686219634233055681109035341004986835312810578656221042566456845 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (128944837905204628478054195909206952129284176339266252656967439862914038904571686219634233055681109035341004986835312810578656221042566456845 : Int) * 1099511627776 < ((110927921816 : Int) + 1) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G027082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (110927921816) 1099511627776 := root129_rdn_cert (110927921816 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 : Nat) := by decide +kernel
  have hInt128 : ((110927921842 : Int) - 1) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 < (128944837933567059073127291188865476920266569751217324669511243328693103754838390199088969713657734692823002268177414078786697727873177207167 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (128944837933567059073127291188865476920266569751217324669511243328693103754838390199088969713657734692823002268177414078786697727873177207167 : Int) * 1099511627776 ≤ (110927921842 : Int) * 1278094336359941378407011009273784495709621866546231993115918523637832166099320053722251184246760371589293793552160031537729033477504163119104 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G027082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (110927921842) 1099511627776 := root129_rup_cert (110927921842 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 = (471060619363180385270772697219426665015175939891142575953822308296683446594419293715434909181836800494556512379974365205910513871 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge134 : q11LiteralS005G027082FS06.c1 = q11LiteralS005G027082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (621595441882705487611964635787757188343440979239245177243215578599339606795088432562903532248570295752807389373864022273654365562541448658741591681 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 = (621595441882705487611964635787757188343440979239245177243215578599339606795088432562903532248570295752807389373864022273654365562541448658741591681 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS06.c1) - q11LiteralS005G027082FS06.c0) = q11LiteralS005G027082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 = (-1062695729133818856918864232731172916797153463935898638097885912951932032280359037385327420163145867733584719435225725791000000000 : Int) * 1162420027285353515623693064548010166353944320277361833282992414422398875194012410904407428685554233733722679564525634794089486129 := by decide +kernel
  have hBridge142 : q11LiteralS005G027082FS06.s1 = q11LiteralS005G027082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (3124971314513553918009729218960206339530777733365272266399477092944334457211497523338916408438961543679749755084630079188443954596131251656000000000 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 = (3124971314513553918009729218960206339530777733365272266399477092944334457211497523338916408438961543679749755084630079188443954596131251656000000000 : Int) * 3186193121877882187529242899118138733541941584596917092399141529940899489597959624744143751660195826238018676390684335684517921690541448658741591681 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G027082C) * q11LiteralS005G027082FS06.s1) - q11LiteralS005G027082FS06.s0) = q11LiteralS005G027082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-322971354507 : Int) * 1099511627776 = (-322971354507 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G027082FS06.v.lo + (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G027082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-322971354496 : Int) * 8589934592 = (-2523213707 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G027082FS06.v.hi + (q11LiteralS005G027082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G027082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (110927921816 : Int) * 137438953472 = (13865990227 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G027082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G027082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (110927921842 : Int) * 549755813888 = (55463960921 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G027082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G027082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G027082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
