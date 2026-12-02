/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
import Li2Lean.P0.Q11CA.Contour.LiteralState082.BoolCertificates082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Shard005.Groups082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Provider
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Provider
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Provider
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G018.Provider
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Provider
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
@[expose] public section
set_option Elab.async false
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
theorem q11ConsumerS005G015082_t : q11ConsumerS005G015082.t = q11LiteralS005G015082T := by
  have hBridge1 : q11ConsumerS005G015082.t = N3.frac (1457562200) (1000000000) := by simp only [q11ConsumerS005G015082, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G015082T = N3.frac (7287811) (5000000) := by simp only [q11LiteralS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1457562200 : Int) * 5000000 = (7287811 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11ConsumerS005G015082.t = q11LiteralS005G015082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11ConsumerS005G015082C000_main : decide (0 ≤ q11ConsumerS005G015082C000.lo ∧ q11ConsumerS005G015082C000.lo ≤ q11ConsumerS005G015082C000.hi ∧ q11ConsumerS005G015082C000.hi ≤ 1 ∧ q11ConsumerS005G015082C000.lower ≤ cellLower q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C000) = true := by
  have he1 : q11ConsumerS005G015082C000.lo = N3.frac (39) 64 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G015082C000.hi = N3.frac (79) 128 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G015082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G015082W.lo = N3.frac (-188082545236881771041836957655451097316891438691) 52420202798672972349440000000000000000000000000 := by simp only [q11EdgeS005G015082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G015082D.lo = N3.frac (4076939842366520200763983277388790414636589) 1341957191646028092145664000000000000000000 := by simp only [q11EdgeS005G015082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G015082D.hi = N3.frac (4076939854473398759333255022650185835597981) 1341957191646028092145664000000000000000000 := by simp only [q11EdgeS005G015082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G015082T.lo = N3.frac (532974989313) 274877906944 := by simp only [q11EdgeS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G015082T.hi = N3.frac (266487494657) 137438953472 := by simp only [q11EdgeS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (64 : Int) ≠ 0 := by decide +kernel
  have he25 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (39) * 3200000000000000000000 = (6126105674500096814997 : Int) * 50000000000000000000 * (64) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (39) 64 = N3.frac (6126105674500096814997) 3200000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G015082C000.lo)) = N3.frac (6126105674500096814997) 3200000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have he31 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((6126105674500096814997 : Int) * 137438953472 - (266487494657 : Int) * 3200000000000000000000) * 13107200000000000000000000 = (-321699087030470877412913 : Int) * 3200000000000000000000 * 137438953472 := by decide +kernel
  have he33 : N3.frac (6126105674500096814997) 3200000000000000000000 - N3.frac (266487494657) 137438953472 = N3.frac (-321699087030470877412913) 13107200000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi)) = N3.frac (-321699087030470877412913) 13107200000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (128 : Int) ≠ 0 := by decide +kernel
  have he37 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (79) * 12800000000000000000000 = (24818581963359366583913 : Int) * 100000000000000000000 * (128) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (79) 128 = N3.frac (24818581963359366583913) 12800000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G015082C000.hi)) = N3.frac (24818581963359366583913) 12800000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he43 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((24818581963359366583913 : Int) * 274877906944 - (532974989313 : Int) * 12800000000000000000000) * 26214400000000000000000000 = (1489615332213199 : Int) * 12800000000000000000000 * 274877906944 := by decide +kernel
  have he45 : N3.frac (24818581963359366583913) 12800000000000000000000 - N3.frac (532974989313) 274877906944 = N3.frac (1489615332213199) 26214400000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)) = N3.frac (1489615332213199) 26214400000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he50 : (4076939842366520200763983277388790414636589 : Int) * (-321699087030470877412913) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (-1311547825167461402109401209905823216556371459013851119597390873757 : Int) * 1341957191646028092145664000000000000000000 * (13107200000000000000000000) := rfl
  have he51 : N3.frac (4076939842366520200763983277388790414636589) 1341957191646028092145664000000000000000000 * N3.frac (-321699087030470877412913) 13107200000000000000000000 = N3.frac (-1311547825167461402109401209905823216556371459013851119597390873757) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi)))) = N3.frac (-1311547825167461402109401209905823216556371459013851119597390873757) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he56 : (4076939842366520200763983277388790414636589 : Int) * (1489615332213199) * ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) = (6073072097700031151998447343672631597333312910192654138211 : Int) * 1341957191646028092145664000000000000000000 * (26214400000000000000000000) := rfl
  have he57 : N3.frac (4076939842366520200763983277388790414636589) 1341957191646028092145664000000000000000000 * N3.frac (1489615332213199) 26214400000000000000000000 = N3.frac (6073072097700031151998447343672631597333312910192654138211) ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))) = N3.frac (6073072097700031151998447343672631597333312910192654138211) ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35178602604685638818743294361599999999999999999999999999999999999999 rfl
  have he61 : (-1311547825167461402109401209905823216556371459013851119597390873757 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) ≤ (6073072097700031151998447343672631597333312910192654138211 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (74540637480408247248763539818602707595267602309113250424388209866844947012426100627635605633258819580078125 * 2 ^ 89) rfl
  have he62 : (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) ≤ (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))))) = N3.frac (-1311547825167461402109401209905823216556371459013851119597390873757) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he67 : (4076939854473398759333255022650185835597981 : Int) * (-321699087030470877412913) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (-1311547829062233181189919169022499821409580944534551484433606128653 : Int) * 1341957191646028092145664000000000000000000 * (13107200000000000000000000) := rfl
  have he68 : N3.frac (4076939854473398759333255022650185835597981) 1341957191646028092145664000000000000000000 * N3.frac (-321699087030470877412913) 13107200000000000000000000 = N3.frac (-1311547829062233181189919169022499821409580944534551484433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi)))) = N3.frac (-1311547829062233181189919169022499821409580944534551484433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he73 : (4076939854473398759333255022650185835597981 : Int) * (1489615332213199) * ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) = (6073072115734623078086468921296814730929980855808345951219 : Int) * 1341957191646028092145664000000000000000000 * (26214400000000000000000000) := rfl
  have he74 : N3.frac (4076939854473398759333255022650185835597981) 1341957191646028092145664000000000000000000 * N3.frac (1489615332213199) 26214400000000000000000000 = N3.frac (6073072115734623078086468921296814730929980855808345951219) ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))) = N3.frac (6073072115734623078086468921296814730929980855808345951219) ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35178602604685638818743294361599999999999999999999999999999999999999 rfl
  have he78 : (-1311547829062233181189919169022499821409580944534551484433606128653 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 90 : Nat) : Int) ≤ (6073072115734623078086468921296814730929980855808345951219 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (74540637701764087792585879931852960059513023937873817595668784605338348174380926138837821781635284423828125 * 2 ^ 89) rfl
  have he79 : (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) ≤ (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))))) = N3.frac (-1311547829062233181189919169022499821409580944534551484433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he83 : (-1311547829062233181189919169022499821409580944534551484433606128653 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) ≤ (-1311547825167461402109401209905823216556371459013851119597390873757 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (6917370000979139370335854902524421046373020007503227756959841988873359150602482259273529052734375 * 2 ^ 93) rfl
  have he84 : (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))) ≤ (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))) (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))) = N3.frac (-1311547829062233181189919169022499821409580944534551484433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-321699087030470877412913 : Int) * (-321699087030470877412913) * ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) = (103490302596238475888574542591174771639899145569 : Int) * 13107200000000000000000000 * 13107200000000000000000000 := rfl
  have he89 : (N3.frac (-321699087030470877412913) 13107200000000000000000000) ^ (2 : Nat) = N3.frac (103490302596238475888574542591174771639899145569) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat) = N3.frac (103490302596238475888574542591174771639899145569) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (1489615332213199 : Int) * (1489615332213199) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (2218953837964639222379589813601 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he94 : (N3.frac (1489615332213199) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (2218953837964639222379589813601) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat) = N3.frac (2218953837964639222379589813601) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171798691839999999999999999999999999999999999999999 rfl
  have he98 : (2218953837964639222379589813601 : Int) * ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) ≤ (103490302596238475888574542591174771639899145569 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3764955275846240523017916824756501811680270918031965265981853008270263671875 * 2 ^ 74) rfl
  have he99 : ((((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)) ≤ ((((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) := by simpa only [he95, he90] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)) = N3.frac (103490302596238475888574542591174771639899145569) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := (max_eq_left he99).trans he90
  have he101 : (52420202798672972349440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he103 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he104 : ((-188082545236881771041836957655451097316891438691 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) + (-1311547829062233181189919169022499821409580944534551484433606128653 : Int) * 52420202798672972349440000000000000000000000000) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (-64421577574440965965818792676389632563859743253927836604433606128653 : Int) * 52420202798672972349440000000000000000000000000 * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := rfl
  have he105 : N3.frac (-188082545236881771041836957655451097316891438691) 52420202798672972349440000000000000000000000000 + N3.frac (-1311547829062233181189919169022499821409580944534551484433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = N3.frac (-64421577574440965965818792676389632563859743253927836604433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G015082W.lo) + (min (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))) (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))))) = N3.frac (-64421577574440965965818792676389632563859743253927836604433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (103490302596238475888574542591174771639899145569) * ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) = (1138393328558623234774319968502922488038890601259 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (103490302596238475888574542591174771639899145569) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) = N3.frac (1138393328558623234774319968502922488038890601259) ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)))) = N3.frac (1138393328558623234774319968502922488038890601259) ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he115 : (((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he117 : ((-64421577574440965965818792676389632563859743253927836604433606128653 : Int) * ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) - (1138393328558623234774319968502922488038890601259 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int)) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (-76076813736101001557899171004229870082620503639711953133477044302861 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) := rfl
  have he118 : N3.frac (-64421577574440965965818792676389632563859743253927836604433606128653) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) - N3.frac (1138393328558623234774319968502922488038890601259) ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) = N3.frac (-76076813736101001557899171004229870082620503639711953133477044302861) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G015082W.lo) + (min (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo)))))) (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G015082C000.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G015082C000.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)))))) = N3.frac (-76076813736101001557899171004229870082620503639711953133477044302861) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C000 = N3.frac (-76076813736101001557899171004229870082620503639711953133477044302861) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 64 := by decide +kernel
  have he124 : (0 : Int) * 64 ≤ (39 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G015082C000.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 64 := by decide +kernel
  have he127 : (0 : Int) < 128 := by decide +kernel
  have he128 : (39 : Int) * 128 ≤ (79 : Int) * 64 := by decide +kernel
  have he129 : (q11ConsumerS005G015082C000.lo) ≤ (q11ConsumerS005G015082C000.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 128 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (79 : Int) * 1 ≤ (1 : Int) * 128 := by decide +kernel
  have he134 : (q11ConsumerS005G015082C000.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) ≤ (-76076813736101001557899171004229870082620503639711953133477044302861 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21044056206519029617129777378192264958689748180144023433261477848569500 rfl
  have he138 : (q11ConsumerS005G015082C000.lower) ≤ (cellLower q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C000) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G015082C000_left : (if q11ConsumerS005G015082C000.lo = 0 then decide (q11ConsumerS005G015082C000.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G015082C000.lo = N3.frac (39) 64 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G015082C000.hi = N3.frac (79) 128 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G015082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 64 := by decide +kernel
  have he7 : (0 : Int) * 64 < (39 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G015082C000.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G015082C000_right : (if q11ConsumerS005G015082C000.hi = 1 then decide (q11ConsumerS005G015082C000.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G015082C000.lo = N3.frac (39) 64 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G015082C000.hi = N3.frac (79) 128 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G015082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G015082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 128 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (79 : Int) * 1 < (1 : Int) * 128 := by decide +kernel
  have he8 : (q11ConsumerS005G015082C000.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G015082C000_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C000 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G015082C000 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G015082C000_main q11ConsumerS005G015082C000_left q11ConsumerS005G015082C000_right
theorem q11ConsumerS005G015082C001_main : decide (0 ≤ q11ConsumerS005G015082C001.lo ∧ q11ConsumerS005G015082C001.lo ≤ q11ConsumerS005G015082C001.hi ∧ q11ConsumerS005G015082C001.hi ≤ 1 ∧ q11ConsumerS005G015082C001.lower ≤ cellLower q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C001) = true := by
  have he1 : q11ConsumerS005G015082C001.lo = N3.frac (79) 128 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G015082C001.hi = N3.frac (5) 8 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G015082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G015082W.lo = N3.frac (-188082545236881771041836957655451097316891438691) 52420202798672972349440000000000000000000000000 := by simp only [q11EdgeS005G015082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G015082D.lo = N3.frac (4076939842366520200763983277388790414636589) 1341957191646028092145664000000000000000000 := by simp only [q11EdgeS005G015082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G015082D.hi = N3.frac (4076939854473398759333255022650185835597981) 1341957191646028092145664000000000000000000 := by simp only [q11EdgeS005G015082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G015082T.lo = N3.frac (532974989313) 274877906944 := by simp only [q11EdgeS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G015082T.hi = N3.frac (266487494657) 137438953472 := by simp only [q11EdgeS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (128 : Int) ≠ 0 := by decide +kernel
  have he25 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (79) * 6400000000000000000000 = (12409290981679683291917 : Int) * 50000000000000000000 * (128) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (79) 128 = N3.frac (12409290981679683291917) 6400000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G015082C001.lo)) = N3.frac (12409290981679683291917) 6400000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have he31 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((12409290981679683291917 : Int) * 137438953472 - (266487494657 : Int) * 6400000000000000000000) * 13107200000000000000000000 = (697123950205391 : Int) * 6400000000000000000000 * 137438953472 := by decide +kernel
  have he33 : N3.frac (12409290981679683291917) 6400000000000000000000 - N3.frac (266487494657) 137438953472 = N3.frac (697123950205391) 13107200000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi)) = N3.frac (697123950205391) 13107200000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (8 : Int) ≠ 0 := by decide +kernel
  have he37 : (160000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (5) * 160000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 * (8) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (5) 8 = N3.frac (314159265358979323847) 160000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G015082C001.hi)) = N3.frac (314159265358979323847) 160000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (160000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he43 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((314159265358979323847 : Int) * 274877906944 - (532974989313 : Int) * 160000000000000000000) * 5242880000000000000000000 = (128679635388960997490371 : Int) * 160000000000000000000 * 274877906944 := by decide +kernel
  have he45 : N3.frac (314159265358979323847) 160000000000000000000 - N3.frac (532974989313) 274877906944 = N3.frac (128679635388960997490371) 5242880000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)) = N3.frac (128679635388960997490371) 5242880000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he50 : (4076939842366520200763983277388790414636589 : Int) * (697123950205391) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (2842132407660292661274882990622334548899757790259173651299 : Int) * 1341957191646028092145664000000000000000000 * (13107200000000000000000000) := rfl
  have he51 : N3.frac (4076939842366520200763983277388790414636589) 1341957191646028092145664000000000000000000 * N3.frac (697123950205391) 13107200000000000000000000 = N3.frac (2842132407660292661274882990622334548899757790259173651299) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi)))) = N3.frac (2842132407660292661274882990622334548899757790259173651299) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5683409775645195622928440570831298828125 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5683409775645195622928440570831298828124)
  have he56 : (4076939842366520200763983277388790414636589 : Int) * (128679635388960997490371) * ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) = (524619132418451943449553693431405278280241650182524594534991784519 : Int) * 1341957191646028092145664000000000000000000 * (5242880000000000000000000) := rfl
  have he57 : N3.frac (4076939842366520200763983277388790414636589) 1341957191646028092145664000000000000000000 * N3.frac (128679635388960997490371) 5242880000000000000000000 = N3.frac (524619132418451943449553693431405278280241650182524594534991784519) ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))) = N3.frac (524619132418451943449553693431405278280241650182524594534991784519) ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7035720520937127763748658872319999999999999999999999999999999999999 rfl
  have he61 : (2842132407660292661274882990622334548899757790259173651299 : Int) * ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) ≤ (524619132418451943449553693431405278280241650182524594534991784519 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (14908127496081649449800162007378419563281093055146778563006248365078306773685096195549704134464263916015625 * 2 ^ 89) rfl
  have he62 : (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) ≤ (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))))) = N3.frac (2842132407660292661274882990622334548899757790259173651299) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he67 : (4076939854473398759333255022650185835597981 : Int) * (697123950205391) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (2842132416100287666681643952325453600303259445704254915571 : Int) * 1341957191646028092145664000000000000000000 * (13107200000000000000000000) := rfl
  have he68 : N3.frac (4076939854473398759333255022650185835597981) 1341957191646028092145664000000000000000000 * N3.frac (697123950205391) 13107200000000000000000000 = N3.frac (2842132416100287666681643952325453600303259445704254915571) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi)))) = N3.frac (2842132416100287666681643952325453600303259445704254915571) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5683409775645195622928440570831298828125 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5683409775645195622928440570831298828124)
  have he73 : (4076939854473398759333255022650185835597981 : Int) * (128679635388960997490371) * ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) = (524619133976360662064677264463343597885199665378398059335074540951 : Int) * 1341957191646028092145664000000000000000000 * (5242880000000000000000000) := rfl
  have he74 : N3.frac (4076939854473398759333255022650185835597981) 1341957191646028092145664000000000000000000 * N3.frac (128679635388960997490371) 5242880000000000000000000 = N3.frac (524619133976360662064677264463343597885199665378398059335074540951) ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))) = N3.frac (524619133976360662064677264463343597885199665378398059335074540951) ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7035720520937127763748658872319999999999999999999999999999999999999 rfl
  have he78 : (2842132416100287666681643952325453600303259445704254915571 : Int) * ((5683409775645195622928440570831298828125 * 2 ^ 90 : Nat) : Int) ≤ (524619133976360662064677264463343597885199665378398059335074540951 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (14908127540352817558564630030169389560928532456185860330818702889124159146500312854186631739139556884765625 * 2 ^ 89) rfl
  have he79 : (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) ≤ (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))))) = N3.frac (2842132416100287666681643952325453600303259445704254915571) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he83 : (2842132407660292661274882990622334548899757790259173651299 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) ≤ (2842132416100287666681643952325453600303259445704254915571 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (14989984412539190917455703045956223450002648283085777875159058385179378092288970947265625 * 2 ^ 93) rfl
  have he84 : (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))) ≤ (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))) := by simpa only [he63, he80] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))) (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))) = N3.frac (2842132407660292661274882990622334548899757790259173651299) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := (min_eq_left he84).trans he63
  have he86 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (697123950205391 : Int) * (697123950205391) * ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) = (485981801949968470471085462881 : Int) * 13107200000000000000000000 * 13107200000000000000000000 := rfl
  have he89 : (N3.frac (697123950205391) 13107200000000000000000000) ^ (2 : Nat) = N3.frac (485981801949968470471085462881) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat) = N3.frac (485981801949968470471085462881) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he93 : (128679635388960997490371 : Int) * (128679635388960997490371) * ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) = (16558448563835943523884370157874395360237717641 : Int) * 5242880000000000000000000 * 5242880000000000000000000 := rfl
  have he94 : (N3.frac (128679635388960997490371) 5242880000000000000000000) ^ (2 : Nat) = N3.frac (16558448563835943523884370157874395360237717641) ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat) = N3.frac (16558448563835943523884370157874395360237717641) ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171798691839999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27487790694399999999999999999999999999999999999999 rfl
  have he98 : (485981801949968470471085462881 : Int) * ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) ≤ (16558448563835943523884370157874395360237717641 : Int) * ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (150598212383883432686409667857146269715158665167473373003304004669189453125 * 2 ^ 74) rfl
  have he99 : ((((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ≤ ((((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)) := by simpa only [he90, he95] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)) = N3.frac (16558448563835943523884370157874395360237717641) ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := (max_eq_right he99).trans he95
  have he101 : (52420202798672972349440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he103 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he104 : ((-188082545236881771041836957655451097316891438691 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) + (2842132407660292661274882990622334548899757790259173651299 : Int) * 52420202798672972349440000000000000000000000000) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (-63110029742536600376968580846092249751827827760493527329740826348701 : Int) * 52420202798672972349440000000000000000000000000 * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := rfl
  have he105 : N3.frac (-188082545236881771041836957655451097316891438691) 52420202798672972349440000000000000000000000000 + N3.frac (2842132407660292661274882990622334548899757790259173651299) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = N3.frac (-63110029742536600376968580846092249751827827760493527329740826348701) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G015082W.lo) + (min (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))) (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))))) = N3.frac (-63110029742536600376968580846092249751827827760493527329740826348701) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he110 : (((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 14551915228366851806640625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14551915228366851806640624)
  have he111 : (1100 : Int) * (16558448563835943523884370157874395360237717641) * ((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) = (182142934202195378762728071736618348962614894051 : Int) * 1 * (((363797880709171295166015625 * 2 ^ 76 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (16558448563835943523884370157874395360237717641) ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) = N3.frac (182142934202195378762728071736618348962614894051) ((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)))) = N3.frac (182142934202195378762728071736618348962614894051) ((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he115 : (((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 14551915228366851806640625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14551915228366851806640624)
  have he116 : (((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 28417048878225978114642202854156494140625 89 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 28417048878225978114642202854156494140624)
  have he117 : ((-63110029742536600376968580846092249751827827760493527329740826348701 : Int) * ((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) - (182142934202195378762728071736618348962614894051 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int)) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) = (-74765266008679702488692915074867749856916497899300520111324613151901 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) * ((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) := rfl
  have he118 : N3.frac (-63110029742536600376968580846092249751827827760493527329740826348701) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) - N3.frac (182142934202195378762728071736618348962614894051) ((14551915228366851806640625 * 2 ^ 74 : Nat) : Int) = N3.frac (-74765266008679702488692915074867749856916497899300520111324613151901) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G015082W.lo) + (min (min (((q11EdgeS005G015082D.lo) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.lo) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo)))))) (min (((q11EdgeS005G015082D.hi) * (((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))))) (((q11EdgeS005G015082D.hi) * (((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G015082C001.lo))) - (q11EdgeS005G015082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G015082C001.hi))) - (q11EdgeS005G015082T.lo))) ^ (2 : Nat)))))) = N3.frac (-74765266008679702488692915074867749856916497899300520111324613151901) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C001 = N3.frac (-74765266008679702488692915074867749856916497899300520111324613151901) ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 128 := by decide +kernel
  have he124 : (0 : Int) * 128 ≤ (79 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G015082C001.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 128 := by decide +kernel
  have he127 : (0 : Int) < 8 := by decide +kernel
  have he128 : (79 : Int) * 8 ≤ (5 : Int) * 128 := by decide +kernel
  have he129 : (q11ConsumerS005G015082C001.lo) ≤ (q11ConsumerS005G015082C001.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 8 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (5 : Int) * 1 ≤ (1 : Int) * 8 := by decide +kernel
  have he134 : (q11ConsumerS005G015082C001.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589301302342819409371647180799999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((28417048878225978114642202854156494140625 * 2 ^ 89 : Nat) : Int) ≤ (-74765266008679702488692915074867749856916497899300520111324613151901 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21699830070229679151732905342873325071541751050349739944337693424049500 rfl
  have he138 : (q11ConsumerS005G015082C001.lower) ≤ (cellLower q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C001) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G015082C001_left : (if q11ConsumerS005G015082C001.lo = 0 then decide (q11ConsumerS005G015082C001.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G015082C001.lo = N3.frac (79) 128 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G015082C001.hi = N3.frac (5) 8 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G015082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 128 := by decide +kernel
  have he7 : (0 : Int) * 128 < (79 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G015082C001.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G015082C001_right : (if q11ConsumerS005G015082C001.hi = 1 then decide (q11ConsumerS005G015082C001.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G015082C001.lo = N3.frac (79) 128 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G015082C001.hi = N3.frac (5) 8 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G015082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G015082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 8 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (5 : Int) * 1 < (1 : Int) * 8 := by decide +kernel
  have he8 : (q11ConsumerS005G015082C001.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G015082C001_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082C001 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G015082C001 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G015082C001_main q11ConsumerS005G015082C001_left q11ConsumerS005G015082C001_right
theorem q11ConsumerS005G015082_positive : decide (0 < q11LiteralS005G015082T) = true := by
  have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11LiteralS005G015082T = N3.frac (7287811) 5000000 := by simp only [q11LiteralS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : (0 : Int) < 1 := by decide +kernel
  have he4 : (0 : Int) < 5000000 := by decide +kernel
  have he5 : (0 : Int) * 5000000 < (7287811 : Int) * 1 := by decide +kernel
  have he6 : ((0 : Rat)) < (q11LiteralS005G015082T) := by simpa only [he1, he2] using (N3.lt he3 he4 he5)
  exact q11DecideTrue082 he6
theorem q11ConsumerS005G015082_ok : q11CheckGrpFrom (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G015082 = true := by
  apply q11CheckGrpFromLiteral082_exact (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G015082 q11LiteralS005G015082T q11LiteralS005G015082C q11LiteralS005G015082S [q11ConsumerS005G015082C000, q11ConsumerS005G015082C001] q11EdgeS005G015082W q11EdgeS005G015082D q11EdgeS005G015082T q11ConsumerS005G015082_t q11ConsumerS005G015082_cells q11LiteralS005G015082C_exact q11LiteralS005G015082S_exact q11EdgeS005G015082WDI_exact q11EdgeS005G015082T_exact q11ConsumerS005G015082_positive
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G015082C000_ok
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G015082C001_ok
  exact q11AllCellsFromNil082_exact _ _ _ _

theorem q11ConsumerS005G016082_t : q11ConsumerS005G016082.t = q11LiteralS005G016082T := by
  have hBridge1 : q11ConsumerS005G016082.t = N3.frac (1537110390) (1000000000) := by simp only [q11ConsumerS005G016082, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G016082T = N3.frac (153711039) (100000000) := by simp only [q11LiteralS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1537110390 : Int) * 100000000 = (153711039 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11ConsumerS005G016082.t = q11LiteralS005G016082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11ConsumerS005G016082C000_main : decide (0 ≤ q11ConsumerS005G016082C000.lo ∧ q11ConsumerS005G016082C000.lo ≤ q11ConsumerS005G016082C000.hi ∧ q11ConsumerS005G016082C000.hi ≤ 1 ∧ q11ConsumerS005G016082C000.lower ≤ cellLower q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C000) = true := by
  have he1 : q11ConsumerS005G016082C000.lo = N3.frac (5) 8 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G016082C000.hi = N3.frac (81) 128 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G016082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G016082W.lo = N3.frac (-38807886806831837350941369156665496525279635903433) 11283376870100352861470720000000000000000000000000 := by simp only [q11EdgeS005G016082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G016082D.lo = N3.frac (2090109078193733159448917113295016227126385839) 693250674898965679808761036800000000000000000 := by simp only [q11EdgeS005G016082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G016082D.hi = N3.frac (24024242344208474586210127111783114684384813) 7968398562057076779411046400000000000000000 := by simp only [q11EdgeS005G016082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G016082T.lo = N3.frac (546468027055) 274877906944 := by simp only [q11EdgeS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G016082T.hi = N3.frac (34154251691) 17179869184 := by simp only [q11EdgeS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (8 : Int) ≠ 0 := by decide +kernel
  have he25 : (80000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (5) * 80000000000000000000 = (157079632679489661923 : Int) * 50000000000000000000 * (8) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (5) 8 = N3.frac (157079632679489661923) 80000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G016082C000.lo)) = N3.frac (157079632679489661923) 80000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (80000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have he31 : (327680000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((157079632679489661923 : Int) * 17179869184 - (34154251691 : Int) * 80000000000000000000) * 327680000000000000000000 = (-8042477220439006872767 : Int) * 80000000000000000000 * 17179869184 := by decide +kernel
  have he33 : N3.frac (157079632679489661923) 80000000000000000000 - N3.frac (34154251691) 17179869184 = N3.frac (-8042477220439006872767) 327680000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi)) = N3.frac (-8042477220439006872767) 327680000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (128 : Int) ≠ 0 := by decide +kernel
  have he37 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (81) * 12800000000000000000000 = (25446900494077325231607 : Int) * 100000000000000000000 * (128) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (81) 128 = N3.frac (25446900494077325231607) 12800000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G016082C000.hi)) = N3.frac (25446900494077325231607) 12800000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he43 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((25446900494077325231607 : Int) * 274877906944 - (546468027055 : Int) * 12800000000000000000000) * 26214400000000000000000000 = (-2084563462778239 : Int) * 12800000000000000000000 * 274877906944 := by decide +kernel
  have he45 : N3.frac (25446900494077325231607) 12800000000000000000000 - N3.frac (546468027055) 274877906944 = N3.frac (-2084563462778239) 26214400000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)) = N3.frac (-2084563462778239) 26214400000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (327680000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1468015405864259271766059100627899169921875 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1468015405864259271766059100627899169921874)
  have he50 : (2090109078193733159448917113295016227126385839 : Int) * (-8042477220439006872767) * ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) = (-16809654649605869931786291504650266825186538284045361222050423546513 : Int) * 693250674898965679808761036800000000000000000 * (327680000000000000000000) := rfl
  have he51 : N3.frac (2090109078193733159448917113295016227126385839) 693250674898965679808761036800000000000000000 * N3.frac (-8042477220439006872767) 327680000000000000000000 = N3.frac (-16809654649605869931786291504650266825186538284045361222050423546513) ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi)))) = N3.frac (-16809654649605869931786291504650266825186538284045361222050423546513) ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((253106104459355046856217086315155029296875 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 253106104459355046856217086315155029296875 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 253106104459355046856217086315155029296874)
  have he56 : (2090109078193733159448917113295016227126385839 : Int) * (-2084563462778239) * ((253106104459355046856217086315155029296875 * 2 ^ 91 : Nat) : Int) = (-150240173021509017257567081728195553762012321023318138170949 : Int) * 693250674898965679808761036800000000000000000 * (26214400000000000000000000) := rfl
  have he57 : N3.frac (2090109078193733159448917113295016227126385839) 693250674898965679808761036800000000000000000 * N3.frac (-2084563462778239) 26214400000000000000000000 = N3.frac (-150240173021509017257567081728195553762012321023318138170949) ((253106104459355046856217086315155029296875 * 2 ^ 91 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))) = N3.frac (-150240173021509017257567081728195553762012321023318138170949) ((253106104459355046856217086315155029296875 * 2 ^ 91 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227164381150893073959734816538623999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((253106104459355046856217086315155029296875 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 626660361795567100578578804244479999999999999999999999999999999999999 rfl
  have he61 : (-16809654649605869931786291504650266825186538284045361222050423546513 : Int) * ((253106104459355046856217086315155029296875 * 2 ^ 91 : Nat) : Int) ≤ (-150240173021509017257567081728195553762012321023318138170949 : Int) * ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (68074019070146336595460196494473719524565002167106830231481468258112987373661406958024599589407444000244140625 * 2 ^ 87) rfl
  have he62 : (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) ≤ (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))))) = N3.frac (-16809654649605869931786291504650266825186538284045361222050423546513) ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (327680000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 16873740297290336457081139087677001953125 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 16873740297290336457081139087677001953124)
  have he67 : (24024242344208474586210127111783114684384813 : Int) * (-8042477220439006872767) * ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) = (-193214421791602863292671377051811595675501815281206552962358087571 : Int) * 7968398562057076779411046400000000000000000 * (327680000000000000000000) := rfl
  have he68 : N3.frac (24024242344208474586210127111783114684384813) 7968398562057076779411046400000000000000000 * N3.frac (-8042477220439006872767) 327680000000000000000000 = N3.frac (-193214421791602863292671377051811595675501815281206552962358087571) ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi)))) = N3.frac (-193214421791602863292671377051811595675501815281206552962358087571) ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 84368701486451682285405695438385009765625 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 84368701486451682285405695438385009765624)
  have he73 : (24024242344208474586210127111783114684384813 : Int) * (-2084563462778239) * ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) = (-50080057811666815770883659085096253652971222516363558484307 : Int) * 7968398562057076779411046400000000000000000 * (26214400000000000000000000) := rfl
  have he74 : N3.frac (24024242344208474586210127111783114684384813) 7968398562057076779411046400000000000000000 * N3.frac (-2084563462778239) 26214400000000000000000000 = N3.frac (-50080057811666815770883659085096253652971222516363558484307) ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))) = N3.frac (-50080057811666815770883659085096253652971222516363558484307) ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2611084840814862919077411684351999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 208886787265189033526192934748159999999999999999999999999999999999999 rfl
  have he78 : (-193214421791602863292671377051811595675501815281206552962358087571 : Int) * ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) ≤ (-50080057811666815770883659085096253652971222516363558484307 : Int) * ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (260819997155171819312014821779890838999889416529252052371020032061474496210505705341347493231296539306640625 * 2 ^ 87) rfl
  have he79 : (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) ≤ (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))))) = N3.frac (-193214421791602863292671377051811595675501815281206552962358087571) ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2611084840814862919077411684351999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227164381150893073959734816538623999999999999999999999999999999999999 rfl
  have he83 : (-193214421791602863292671377051811595675501815281206552962358087571 : Int) * ((1468015405864259271766059100627899169921875 * 2 ^ 87 : Nat) : Int) ≤ (-16809654649605869931786291504650266825186538284045361222050423546513 : Int) * ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (195159905054153605733109113413023676042044980767555466461701055188455923183937557041645050048828125 * 2 ^ 89) rfl
  have he84 : (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))) ≤ (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))) (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))) = N3.frac (-193214421791602863292671377051811595675501815281206552962358087571) ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (327680000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he88 : (-8042477220439006872767 : Int) * (-8042477220439006872767) * ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) = (64681439841280333947496798769816660926236289 : Int) * 327680000000000000000000 * 327680000000000000000000 := rfl
  have he89 : (N3.frac (-8042477220439006872767) 327680000000000000000000) ^ (2 : Nat) = N3.frac (64681439841280333947496798769816660926236289) ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat) = N3.frac (64681439841280333947496798769816660926236289) ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (-2084563462778239 : Int) * (-2084563462778239) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (4345404830350002612812491941121 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he94 : (N3.frac (-2084563462778239) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (4345404830350002612812491941121) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat) = N3.frac (4345404830350002612812491941121) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107374182399999999999999999999999999999999999999 rfl
  have he98 : (4345404830350002612812491941121 : Int) * ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) ≤ (64681439841280333947496798769816660926236289 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (150598212707043470043054069456711301287367062642806558869779109954833984375 * 2 ^ 68) rfl
  have he99 : ((((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)) ≤ ((((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) := by simpa only [he95, he90] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)) = N3.frac (64681439841280333947496798769816660926236289) ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) := (max_eq_left he99).trans he90
  have he101 : (11283376870100352861470720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 16873740297290336457081139087677001953125 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 16873740297290336457081139087677001953124)
  have he103 : (((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 489338468621419757255353033542633056640625 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 489338468621419757255353033542633056640624)
  have he104 : ((-38807886806831837350941369156665496525279635903433 : Int) * ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) + (-193214421791602863292671377051811595675501815281206552962358087571 : Int) * 11283376870100352861470720000000000000000000000000) * ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) = (-266038538016663687400931931405348486255335917424455223047108384539559 : Int) * 11283376870100352861470720000000000000000000000000 * ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) := rfl
  have he105 : N3.frac (-38807886806831837350941369156665496525279635903433) 11283376870100352861470720000000000000000000000000 + N3.frac (-193214421791602863292671377051811595675501815281206552962358087571) ((16873740297290336457081139087677001953125 * 2 ^ 87 : Nat) : Int) = N3.frac (-266038538016663687400931931405348486255335917424455223047108384539559) ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G016082W.lo) + (min (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))) (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))))) = N3.frac (-266038538016663687400931931405348486255335917424455223047108384539559) ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he110 : (((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 14551915228366851806640625 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14551915228366851806640624)
  have he111 : (1100 : Int) * (64681439841280333947496798769816660926236289) * ((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) = (711495838254083673422464786467983270188599179 : Int) * 1 * (((363797880709171295166015625 * 2 ^ 68 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (64681439841280333947496798769816660926236289) ((363797880709171295166015625 * 2 ^ 68 : Nat) : Int) = N3.frac (711495838254083673422464786467983270188599179) ((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)))) = N3.frac (711495838254083673422464786467983270188599179) ((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 489338468621419757255353033542633056640625 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 489338468621419757255353033542633056640624)
  have he115 : (((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 14551915228366851806640625 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14551915228366851806640624)
  have he116 : (((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 489338468621419757255353033542633056640625 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 489338468621419757255353033542633056640624)
  have he117 : ((-266038538016663687400931931405348486255335917424455223047108384539559 : Int) * ((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) - (711495838254083673422464786467983270188599179 : Int) * ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int)) * ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) = (-316214011044968622069888048733889909356212413326826227747971375317927 : Int) * ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) * ((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) := rfl
  have he118 : N3.frac (-266038538016663687400931931405348486255335917424455223047108384539559) ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) - N3.frac (711495838254083673422464786467983270188599179) ((14551915228366851806640625 * 2 ^ 66 : Nat) : Int) = N3.frac (-316214011044968622069888048733889909356212413326826227747971375317927) ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G016082W.lo) + (min (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo)))))) (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G016082C000.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G016082C000.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)))))) = N3.frac (-316214011044968622069888048733889909356212413326826227747971375317927) ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C000 = N3.frac (-316214011044968622069888048733889909356212413326826227747971375317927) ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 8 := by decide +kernel
  have he124 : (0 : Int) * 8 ≤ (5 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G016082C000.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 8 := by decide +kernel
  have he127 : (0 : Int) < 128 := by decide +kernel
  have he128 : (5 : Int) * 128 ≤ (81 : Int) * 8 := by decide +kernel
  have he129 : (q11ConsumerS005G016082C000.lo) ≤ (q11ConsumerS005G016082C000.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 128 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (81 : Int) * 1 ≤ (1 : Int) * 128 := by decide +kernel
  have he134 : (q11ConsumerS005G016082C000.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75721460383631024653244938846207999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((489338468621419757255353033542633056640625 * 2 ^ 87 : Nat) : Int) ≤ (-316214011044968622069888048733889909356212413326826227747971375317927 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96241379906132300775305725217467717321893793336586886126014312341036500 rfl
  have he138 : (q11ConsumerS005G016082C000.lower) ≤ (cellLower q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C000) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G016082C000_left : (if q11ConsumerS005G016082C000.lo = 0 then decide (q11ConsumerS005G016082C000.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G016082C000.lo = N3.frac (5) 8 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G016082C000.hi = N3.frac (81) 128 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G016082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 8 := by decide +kernel
  have he7 : (0 : Int) * 8 < (5 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G016082C000.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G016082C000_right : (if q11ConsumerS005G016082C000.hi = 1 then decide (q11ConsumerS005G016082C000.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G016082C000.lo = N3.frac (5) 8 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G016082C000.hi = N3.frac (81) 128 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G016082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G016082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 128 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (81 : Int) * 1 < (1 : Int) * 128 := by decide +kernel
  have he8 : (q11ConsumerS005G016082C000.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G016082C000_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C000 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G016082C000 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G016082C000_main q11ConsumerS005G016082C000_left q11ConsumerS005G016082C000_right
theorem q11ConsumerS005G016082C001_main : decide (0 ≤ q11ConsumerS005G016082C001.lo ∧ q11ConsumerS005G016082C001.lo ≤ q11ConsumerS005G016082C001.hi ∧ q11ConsumerS005G016082C001.hi ≤ 1 ∧ q11ConsumerS005G016082C001.lower ≤ cellLower q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C001) = true := by
  have he1 : q11ConsumerS005G016082C001.lo = N3.frac (81) 128 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G016082C001.hi = N3.frac (41) 64 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G016082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G016082W.lo = N3.frac (-38807886806831837350941369156665496525279635903433) 11283376870100352861470720000000000000000000000000 := by simp only [q11EdgeS005G016082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G016082D.lo = N3.frac (2090109078193733159448917113295016227126385839) 693250674898965679808761036800000000000000000 := by simp only [q11EdgeS005G016082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G016082D.hi = N3.frac (24024242344208474586210127111783114684384813) 7968398562057076779411046400000000000000000 := by simp only [q11EdgeS005G016082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G016082T.lo = N3.frac (546468027055) 274877906944 := by simp only [q11EdgeS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G016082T.hi = N3.frac (34154251691) 17179869184 := by simp only [q11EdgeS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (128 : Int) ≠ 0 := by decide +kernel
  have he25 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (81) * 6400000000000000000000 = (12723450247038662615763 : Int) * 50000000000000000000 * (128) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (81) 128 = N3.frac (12723450247038662615763) 6400000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G016082C001.lo)) = N3.frac (12723450247038662615763) 6400000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have he31 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((12723450247038662615763 : Int) * 17179869184 - (34154251691 : Int) * 6400000000000000000000) * 1638400000000000000000000 = (-136245680911547 : Int) * 6400000000000000000000 * 17179869184 := by decide +kernel
  have he33 : N3.frac (12723450247038662615763) 6400000000000000000000 - N3.frac (34154251691) 17179869184 = N3.frac (-136245680911547) 1638400000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi)) = N3.frac (-136245680911547) 1638400000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (64 : Int) ≠ 0 := by decide +kernel
  have he37 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (41) * 6400000000000000000000 = (12880529879718152277727 : Int) * 100000000000000000000 * (64) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (41) 64 = N3.frac (12880529879718152277727) 6400000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G016082C001.hi)) = N3.frac (12880529879718152277727) 6400000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he43 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((12880529879718152277727 : Int) * 274877906944 - (546468027055 : Int) * 6400000000000000000000) * 26214400000000000000000000 = (643398173370626192460417 : Int) * 6400000000000000000000 * 274877906944 := by decide +kernel
  have he45 : N3.frac (12880529879718152277727) 6400000000000000000000 - N3.frac (546468027055) 274877906944 = N3.frac (643398173370626192460417) 26214400000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)) = N3.frac (643398173370626192460417) 26214400000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7340077029321296358830295503139495849609375 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7340077029321296358830295503139495849609374)
  have he50 : (2090109078193733159448917113295016227126385839 : Int) * (-136245680911547) * ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) = (-284768334537911005947929017660698574348601041365301152382933 : Int) * 693250674898965679808761036800000000000000000 * (1638400000000000000000000) := rfl
  have he51 : N3.frac (2090109078193733159448917113295016227126385839) 693250674898965679808761036800000000000000000 * N3.frac (-136245680911547) 1638400000000000000000000 = N3.frac (-284768334537911005947929017660698574348601041365301152382933) ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi)))) = N3.frac (-284768334537911005947929017660698574348601041365301152382933) ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((2446692343107098786276765167713165283203125 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2446692343107098786276765167713165283203125 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2446692343107098786276765167713165283203124)
  have he56 : (2090109078193733159448917113295016227126385839 : Int) * (643398173370626192460417) * ((2446692343107098786276765167713165283203125 * 2 ^ 91 : Nat) : Int) = (448257454351737074772282089375950819612208732098561039825381425611621 : Int) * 693250674898965679808761036800000000000000000 * (26214400000000000000000000) := rfl
  have he57 : N3.frac (2090109078193733159448917113295016227126385839) 693250674898965679808761036800000000000000000 * N3.frac (643398173370626192460417) 26214400000000000000000000 = N3.frac (448257454351737074772282089375950819612208732098561039825381425611621) ((2446692343107098786276765167713165283203125 * 2 ^ 91 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))) = N3.frac (448257454351737074772282089375950819612208732098561039825381425611621) ((2446692343107098786276765167713165283203125 * 2 ^ 91 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1135821905754465369798674082693119999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((2446692343107098786276765167713165283203125 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6057716830690481972259595107696639999999999999999999999999999999999999 rfl
  have he61 : (-284768334537911005947929017660698574348601041365301152382933 : Int) * ((2446692343107098786276765167713165283203125 * 2 ^ 91 : Nat) : Int) ≤ (448257454351737074772282089375950819612208732098561039825381425611621 : Int) * ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3290244255057072935457716003308118275375369627301600212043896020508608673401494682338015991263091564178466796875 * 2 ^ 87) rfl
  have he62 : (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) ≤ (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))))) = N3.frac (-284768334537911005947929017660698574348601041365301152382933) ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 84368701486451682285405695438385009765625 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 84368701486451682285405695438385009765624)
  have he67 : (24024242344208474586210127111783114684384813 : Int) * (-136245680911547) * ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) = (-3273199256570703717897119774867409211056557070064763135711 : Int) * 7968398562057076779411046400000000000000000 * (1638400000000000000000000) := rfl
  have he68 : N3.frac (24024242344208474586210127111783114684384813) 7968398562057076779411046400000000000000000 * N3.frac (-136245680911547) 1638400000000000000000000 = N3.frac (-3273199256570703717897119774867409211056557070064763135711) ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi)))) = N3.frac (-3273199256570703717897119774867409211056557070064763135711) ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 84368701486451682285405695438385009765625 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 84368701486451682285405695438385009765624)
  have he73 : (24024242344208474586210127111783114684384813 : Int) * (643398173370626192460417) * ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) = (15457153640876983146664836555228291127017902532945320418462498447021 : Int) * 7968398562057076779411046400000000000000000 * (26214400000000000000000000) := rfl
  have he74 : N3.frac (24024242344208474586210127111783114684384813) 7968398562057076779411046400000000000000000 * N3.frac (643398173370626192460417) 26214400000000000000000000 = N3.frac (15457153640876983146664836555228291127017902532945320418462498447021) ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))) = N3.frac (15457153640876983146664836555228291127017902532945320418462498447021) ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13055424204074314595387058421759999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 208886787265189033526192934748159999999999999999999999999999999999999 rfl
  have he78 : (-3273199256570703717897119774867409211056557070064763135711 : Int) * ((84368701486451682285405695438385009765625 * 2 ^ 91 : Nat) : Int) ≤ (15457153640876983146664836555228291127017902532945320418462498447021 : Int) * ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (1304099985775859096564225188079284870410396309044389025037100252125088639843643959684413857758045196533203125 * 2 ^ 87) rfl
  have he79 : (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) ≤ (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))))) = N3.frac (-3273199256570703717897119774867409211056557070064763135711) ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13055424204074314595387058421759999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1135821905754465369798674082693119999999999999999999999999999999999999 rfl
  have he83 : (-3273199256570703717897119774867409211056557070064763135711 : Int) * ((7340077029321296358830295503139495849609375 * 2 ^ 87 : Nat) : Int) ≤ (-284768334537911005947929017660698574348601041365301152382933 : Int) * ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (16530786113488422828722271484216693441016342588494737174730560507232439704239368438720703125 * 2 ^ 89) rfl
  have he84 : (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))) ≤ (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))) (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))) = N3.frac (-3273199256570703717897119774867409211056557070064763135711) ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-136245680911547 : Int) * (-136245680911547) * ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) = (18562885567051082564837933209 : Int) * 1638400000000000000000000 * 1638400000000000000000000 := rfl
  have he89 : (N3.frac (-136245680911547) 1638400000000000000000000) ^ (2 : Nat) = N3.frac (18562885567051082564837933209) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat) = N3.frac (18562885567051082564837933209) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (643398173370626192460417 : Int) * (643398173370626192460417) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (413961209496658359327321119773988063096111813889 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he94 : (N3.frac (643398173370626192460417) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (413961209496658359327321119773988063096111813889) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat) = N3.frac (413961209496658359327321119773988063096111813889) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2684354559999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he98 : (18562885567051082564837933209 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) ≤ (413961209496658359327321119773988063096111813889 : Int) * ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3764955267767239589149743684255653774904211899274741881527006626129150390625 * 2 ^ 68) rfl
  have he99 : ((((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ≤ ((((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)) := by simpa only [he90, he95] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)) = N3.frac (413961209496658359327321119773988063096111813889) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := (max_eq_right he99).trans he95
  have he101 : (11283376870100352861470720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 84368701486451682285405695438385009765625 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 84368701486451682285405695438385009765624)
  have he103 : (((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2446692343107098786276765167713165283203125 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2446692343107098786276765167713165283203124)
  have he104 : ((-38807886806831837350941369156665496525279635903433 : Int) * ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) + (-3273199256570703717897119774867409211056557070064763135711 : Int) * 11283376870100352861470720000000000000000000000000) * ((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) = (-1302176599018458800267772715173246223374886691027141320087878130935619 : Int) * 11283376870100352861470720000000000000000000000000 * ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) := rfl
  have he105 : N3.frac (-38807886806831837350941369156665496525279635903433) 11283376870100352861470720000000000000000000000000 + N3.frac (-3273199256570703717897119774867409211056557070064763135711) ((84368701486451682285405695438385009765625 * 2 ^ 87 : Nat) : Int) = N3.frac (-1302176599018458800267772715173246223374886691027141320087878130935619) ((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G016082W.lo) + (min (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))) (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))))) = N3.frac (-1302176599018458800267772715173246223374886691027141320087878130935619) ((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (413961209496658359327321119773988063096111813889) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = (4553573304463241952600532317513868694057229952779 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (413961209496658359327321119773988063096111813889) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = N3.frac (4553573304463241952600532317513868694057229952779) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)))) = N3.frac (4553573304463241952600532317513868694057229952779) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2446692343107098786276765167713165283203125 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2446692343107098786276765167713165283203124)
  have he115 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 12233461715535493931383825838565826416015625 87 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12233461715535493931383825838565826416015624)
  have he117 : ((-1302176599018458800267772715173246223374886691027141320087878130935619 : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) - (4553573304463241952600532317513868694057229952779 : Int) * ((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int)) * ((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) = (-7765269804171565879371237870941404676123848850853110551047127149651023 : Int) * ((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := rfl
  have he118 : N3.frac (-1302176599018458800267772715173246223374886691027141320087878130935619) ((2446692343107098786276765167713165283203125 * 2 ^ 87 : Nat) : Int) - N3.frac (4553573304463241952600532317513868694057229952779) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = N3.frac (-7765269804171565879371237870941404676123848850853110551047127149651023) ((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G016082W.lo) + (min (min (((q11EdgeS005G016082D.lo) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.lo) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo)))))) (min (((q11EdgeS005G016082D.hi) * (((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))))) (((q11EdgeS005G016082D.hi) * (((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G016082C001.lo))) - (q11EdgeS005G016082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G016082C001.hi))) - (q11EdgeS005G016082T.lo))) ^ (2 : Nat)))))) = N3.frac (-7765269804171565879371237870941404676123848850853110551047127149651023) ((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C001 = N3.frac (-7765269804171565879371237870941404676123848850853110551047127149651023) ((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 128 := by decide +kernel
  have he124 : (0 : Int) * 128 ≤ (81 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G016082C001.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 128 := by decide +kernel
  have he127 : (0 : Int) < 64 := by decide +kernel
  have he128 : (81 : Int) * 64 ≤ (41 : Int) * 128 := by decide +kernel
  have he129 : (q11ConsumerS005G016082C001.lo) ≤ (q11ConsumerS005G016082C001.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 64 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (41 : Int) * 1 ≤ (1 : Int) * 64 := by decide +kernel
  have he134 : (q11ConsumerS005G016082C001.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1893036509590775616331123471155199999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((12233461715535493931383825838565826416015625 * 2 ^ 87 : Nat) : Int) ≤ (-7765269804171565879371237870941404676123848850853110551047127149651023 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2476074733629632355570624804139614461938075574573444724476436425174488500 rfl
  have he138 : (q11ConsumerS005G016082C001.lower) ≤ (cellLower q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C001) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G016082C001_left : (if q11ConsumerS005G016082C001.lo = 0 then decide (q11ConsumerS005G016082C001.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G016082C001.lo = N3.frac (81) 128 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G016082C001.hi = N3.frac (41) 64 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G016082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 128 := by decide +kernel
  have he7 : (0 : Int) * 128 < (81 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G016082C001.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G016082C001_right : (if q11ConsumerS005G016082C001.hi = 1 then decide (q11ConsumerS005G016082C001.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G016082C001.lo = N3.frac (81) 128 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G016082C001.hi = N3.frac (41) 64 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G016082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G016082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 64 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (41 : Int) * 1 < (1 : Int) * 64 := by decide +kernel
  have he8 : (q11ConsumerS005G016082C001.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G016082C001_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082C001 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G016082C001 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G016082C001_main q11ConsumerS005G016082C001_left q11ConsumerS005G016082C001_right
theorem q11ConsumerS005G016082_positive : decide (0 < q11LiteralS005G016082T) = true := by
  have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11LiteralS005G016082T = N3.frac (153711039) 100000000 := by simp only [q11LiteralS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : (0 : Int) < 1 := by decide +kernel
  have he4 : (0 : Int) < 100000000 := by decide +kernel
  have he5 : (0 : Int) * 100000000 < (153711039 : Int) * 1 := by decide +kernel
  have he6 : ((0 : Rat)) < (q11LiteralS005G016082T) := by simpa only [he1, he2] using (N3.lt he3 he4 he5)
  exact q11DecideTrue082 he6
theorem q11ConsumerS005G016082_ok : q11CheckGrpFrom (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G016082 = true := by
  apply q11CheckGrpFromLiteral082_exact (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G016082 q11LiteralS005G016082T q11LiteralS005G016082C q11LiteralS005G016082S [q11ConsumerS005G016082C000, q11ConsumerS005G016082C001] q11EdgeS005G016082W q11EdgeS005G016082D q11EdgeS005G016082T q11ConsumerS005G016082_t q11ConsumerS005G016082_cells q11LiteralS005G016082C_exact q11LiteralS005G016082S_exact q11EdgeS005G016082WDI_exact q11EdgeS005G016082T_exact q11ConsumerS005G016082_positive
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G016082C000_ok
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G016082C001_ok
  exact q11AllCellsFromNil082_exact _ _ _ _

theorem q11ConsumerS005G017082_t : q11ConsumerS005G017082.t = q11LiteralS005G017082T := by
  have hBridge1 : q11ConsumerS005G017082.t = N3.frac (1622897326) (1000000000) := by simp only [q11ConsumerS005G017082, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G017082T = N3.frac (811448663) (500000000) := by simp only [q11LiteralS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1622897326 : Int) * 500000000 = (811448663 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11ConsumerS005G017082.t = q11LiteralS005G017082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11ConsumerS005G017082C000_main : decide (0 ≤ q11ConsumerS005G017082C000.lo ∧ q11ConsumerS005G017082C000.lo ≤ q11ConsumerS005G017082C000.hi ∧ q11ConsumerS005G017082C000.hi ≤ 1 ∧ q11ConsumerS005G017082C000.lower ≤ cellLower q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C000) = true := by
  have he1 : q11ConsumerS005G017082C000.lo = N3.frac (41) 64 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G017082C000.hi = N3.frac (83) 128 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G017082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G017082W.lo = N3.frac (-3010513619715018766287569084993566442394183973210411) 914474638117026467665674240000000000000000000000000 := by simp only [q11EdgeS005G017082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G017082D.lo = N3.frac (7458005307251274053587410485544825751958257667) 2497125411818226941039067791360000000000000000 := by simp only [q11EdgeS005G017082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G017082D.hi = N3.frac (7458005328592182769267382400992348192018682243) 2497125411818226941039067791360000000000000000 := by simp only [q11EdgeS005G017082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G017082T.lo = N3.frac (34997566549) 17179869184 := by simp only [q11EdgeS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G017082T.hi = N3.frac (559961064785) 274877906944 := by simp only [q11EdgeS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (64 : Int) ≠ 0 := by decide +kernel
  have he25 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (41) * 3200000000000000000000 = (6440264939859076138843 : Int) * 50000000000000000000 * (64) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (41) 64 = N3.frac (6440264939859076138843) 3200000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G017082C000.lo)) = N3.frac (6440264939859076138843) 3200000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he31 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((6440264939859076138843 : Int) * 274877906944 - (559961064785 : Int) * 3200000000000000000000) * 26214400000000000000000000 = (-643398179969522733488769 : Int) * 3200000000000000000000 * 274877906944 := by decide +kernel
  have he33 : N3.frac (6440264939859076138843) 3200000000000000000000 - N3.frac (559961064785) 274877906944 = N3.frac (-643398179969522733488769) 26214400000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi)) = N3.frac (-643398179969522733488769) 26214400000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (128 : Int) ≠ 0 := by decide +kernel
  have he37 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (83) * 12800000000000000000000 = (26075219024795283879301 : Int) * 100000000000000000000 * (128) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (83) 128 = N3.frac (26075219024795283879301) 12800000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G017082C000.hi)) = N3.frac (26075219024795283879301) 12800000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have he43 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((26075219024795283879301 : Int) * 17179869184 - (34997566549 : Int) * 12800000000000000000000) * 1638400000000000000000000 = (-276185352902597 : Int) * 12800000000000000000000 * 17179869184 := by decide +kernel
  have he45 : N3.frac (26075219024795283879301) 12800000000000000000000 - N3.frac (34997566549) 17179869184 = N3.frac (-276185352902597) 1638400000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)) = N3.frac (-276185352902597) 1638400000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he50 : (7458005307251274053587410485544825751958257667 : Int) * (-643398179969522733488769) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) = (-4798467040888510913368090057910999347918390159617197406186929552641923 : Int) * 2497125411818226941039067791360000000000000000 * (26214400000000000000000000) := rfl
  have he51 : N3.frac (7458005307251274053587410485544825751958257667) 2497125411818226941039067791360000000000000000 * N3.frac (-643398179969522733488769) 26214400000000000000000000 = N3.frac (-4798467040888510913368090057910999347918390159617197406186929552641923) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi)))) = N3.frac (-4798467040888510913368090057910999347918390159617197406186929552641923) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 88 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he56 : (7458005307251274053587410485544825751958257667 : Int) * (-276185352902597) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) = (-2059791827732634493247584034664524554104559172307361279461199 : Int) * 2497125411818226941039067791360000000000000000 * (1638400000000000000000000) := rfl
  have he57 : N3.frac (7458005307251274053587410485544825751958257667) 2497125411818226941039067791360000000000000000 * N3.frac (-276185352902597) 1638400000000000000000000 = N3.frac (-2059791827732634493247584034664524554104559172307361279461199) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))) = N3.frac (-2059791827732634493247584034664524554104559172307361279461199) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4091290274722983020198408669364223999999999999999999999999999999999999 rfl
  have he61 : (-4798467040888510913368090057910999347918390159617197406186929552641923 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) ≤ (-2059791827732634493247584034664524554104559172307361279461199 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (63434159264978488656472754768675833018853777293175144286089105471427726112260478379779538954608142375946044921875 * 2 ^ 88) rfl
  have he62 : (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) ≤ (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))))) = N3.frac (-4798467040888510913368090057910999347918390159617197406186929552641923) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he67 : (7458005328592182769267382400992348192018682243 : Int) * (-643398179969522733488769) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) = (-4798467054619212739932308888241418192797015049090026125756709420228867 : Int) * 2497125411818226941039067791360000000000000000 * (26214400000000000000000000) := rfl
  have he68 : N3.frac (7458005328592182769267382400992348192018682243) 2497125411818226941039067791360000000000000000 * N3.frac (-643398179969522733488769) 26214400000000000000000000 = N3.frac (-4798467054619212739932308888241418192797015049090026125756709420228867) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi)))) = N3.frac (-4798467054619212739932308888241418192797015049090026125756709420228867) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 88 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he73 : (7458005328592182769267382400992348192018682243 : Int) * (-276185352902597) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) = (-2059791833626680898149765181529108387707733846930591072485071 : Int) * 2497125411818226941039067791360000000000000000 * (1638400000000000000000000) := rfl
  have he74 : N3.frac (7458005328592182769267382400992348192018682243) 2497125411818226941039067791360000000000000000 * N3.frac (-276185352902597) 1638400000000000000000000 = N3.frac (-2059791833626680898149765181529108387707733846930591072485071) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))) = N3.frac (-2059791833626680898149765181529108387707733846930591072485071) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4091290274722983020198408669364223999999999999999999999999999999999999 rfl
  have he78 : (-4798467054619212739932308888241418192797015049090026125756709420228867 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) ≤ (-2059791833626680898149765181529108387707733846930591072485071 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (63434159446493859933239367896472272452876427240221389168015701996185526439375884294509000028483569622039794921875 * 2 ^ 88) rfl
  have he79 : (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) ≤ (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))))) = N3.frac (-4798467054619212739932308888241418192797015049090026125756709420228867) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he83 : (-4798467054619212739932308888241418192797015049090026125756709420228867 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) ≤ (-4798467040888510913368090057910999347918390159617197406186929552641923 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (1418088847839409088437237184768895566816464377549237297216241363613964630837828735820949077606201171875 * 2 ^ 99) rfl
  have he84 : (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))) ≤ (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))) (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))) = N3.frac (-4798467054619212739932308888241418192797015049090026125756709420228867) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-643398179969522733488769 : Int) * (-643398179969522733488769) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (413961217988094364391526913854836602610249135361 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he89 : (N3.frac (-643398179969522733488769) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (413961217988094364391526913854836602610249135361) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat) = N3.frac (413961217988094364391526913854836602610249135361) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (-276185352902597 : Int) * (-276185352902597) * ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) = (76278349157932045132969344409 : Int) * 1638400000000000000000000 * 1638400000000000000000000 := rfl
  have he94 : (N3.frac (-276185352902597) 1638400000000000000000000) ^ (2 : Nat) = N3.frac (76278349157932045132969344409) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat) = N3.frac (76278349157932045132969344409) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2684354559999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he98 : (76278349157932045132969344409 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) ≤ (413961217988094364391526913854836602610249135361 : Int) * ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3764955344996400025268208350318973758204237734908019774593412876129150390625 * 2 ^ 68) rfl
  have he99 : ((((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)) ≤ ((((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) := by simpa only [he95, he90] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)) = N3.frac (413961217988094364391526913854836602610249135361) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := (max_eq_left he99).trans he90
  have he101 : (914474638117026467665674240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he103 : (((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 39659015573175023120711557567119598388671875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 39659015573175023120711557567119598388671874)
  have he104 : ((-3010513619715018766287569084993566442394183973210411 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) + (-4798467054619212739932308888241418192797015049090026125756709420228867 : Int) * 914474638117026467665674240000000000000000000000000) * ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) = (-660898278205786960281365754234124866602695450424572846963202928260686601 : Int) * 914474638117026467665674240000000000000000000000000 * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := rfl
  have he105 : N3.frac (-3010513619715018766287569084993566442394183973210411) 914474638117026467665674240000000000000000000000000 + N3.frac (-4798467054619212739932308888241418192797015049090026125756709420228867) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) = N3.frac (-660898278205786960281365754234124866602695450424572846963202928260686601) ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G017082W.lo) + (min (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))) (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))))) = N3.frac (-660898278205786960281365754234124866602695450424572846963202928260686601) ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (413961217988094364391526913854836602610249135361) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = (4553573397869038008306796052403202628712740488971 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (413961217988094364391526913854836602610249135361) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = N3.frac (4553573397869038008306796052403202628712740488971) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)))) = N3.frac (4553573397869038008306796052403202628712740488971) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 39659015573175023120711557567119598388671875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 39659015573175023120711557567119598388671874)
  have he115 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 991475389329375578017788939177989959716796875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 991475389329375578017788939177989959716796874)
  have he117 : ((-660898278205786960281365754234124866602695450424572846963202928260686601 : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) - (4553573397869038008306796052403202628712740488971 : Int) * ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int)) * ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) = (-19775681474797492064896326411066245292993765617474918891458576564931226593 : Int) * ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := rfl
  have he118 : N3.frac (-660898278205786960281365754234124866602695450424572846963202928260686601) ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) - N3.frac (4553573397869038008306796052403202628712740488971) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = N3.frac (-19775681474797492064896326411066245292993765617474918891458576564931226593) ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G017082W.lo) + (min (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo)))))) (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G017082C000.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G017082C000.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)))))) = N3.frac (-19775681474797492064896326411066245292993765617474918891458576564931226593) ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C000 = N3.frac (-19775681474797492064896326411066245292993765617474918891458576564931226593) ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 64 := by decide +kernel
  have he124 : (0 : Int) * 64 ≤ (41 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G017082C000.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 64 := by decide +kernel
  have he127 : (0 : Int) < 128 := by decide +kernel
  have he128 : (41 : Int) * 128 ≤ (83 : Int) * 64 := by decide +kernel
  have he129 : (q11ConsumerS005G017082C000.lo) ≤ (q11ConsumerS005G017082C000.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 128 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (83 : Int) * 1 ≤ (1 : Int) * 128 := by decide +kernel
  have he134 : (q11ConsumerS005G017082C000.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4909548329667579624238090403237068799999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) ≤ (-19775681474797492064896326411066245292993765617474918891458576564931226593 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6603332101954653925367582458940191452703117191262540554270711717534386703500 rfl
  have he138 : (q11ConsumerS005G017082C000.lower) ≤ (cellLower q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C000) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G017082C000_left : (if q11ConsumerS005G017082C000.lo = 0 then decide (q11ConsumerS005G017082C000.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G017082C000.lo = N3.frac (41) 64 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G017082C000.hi = N3.frac (83) 128 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G017082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 64 := by decide +kernel
  have he7 : (0 : Int) * 64 < (41 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G017082C000.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G017082C000_right : (if q11ConsumerS005G017082C000.hi = 1 then decide (q11ConsumerS005G017082C000.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G017082C000.lo = N3.frac (41) 64 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G017082C000.hi = N3.frac (83) 128 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G017082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G017082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 128 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (83 : Int) * 1 < (1 : Int) * 128 := by decide +kernel
  have he8 : (q11ConsumerS005G017082C000.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G017082C000_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C000 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G017082C000 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G017082C000_main q11ConsumerS005G017082C000_left q11ConsumerS005G017082C000_right
theorem q11ConsumerS005G017082C001_main : decide (0 ≤ q11ConsumerS005G017082C001.lo ∧ q11ConsumerS005G017082C001.lo ≤ q11ConsumerS005G017082C001.hi ∧ q11ConsumerS005G017082C001.hi ≤ 1 ∧ q11ConsumerS005G017082C001.lower ≤ cellLower q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C001) = true := by
  have he1 : q11ConsumerS005G017082C001.lo = N3.frac (83) 128 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G017082C001.hi = N3.frac (21) 32 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G017082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G017082W.lo = N3.frac (-3010513619715018766287569084993566442394183973210411) 914474638117026467665674240000000000000000000000000 := by simp only [q11EdgeS005G017082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G017082D.lo = N3.frac (7458005307251274053587410485544825751958257667) 2497125411818226941039067791360000000000000000 := by simp only [q11EdgeS005G017082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G017082D.hi = N3.frac (7458005328592182769267382400992348192018682243) 2497125411818226941039067791360000000000000000 := by simp only [q11EdgeS005G017082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G017082T.lo = N3.frac (34997566549) 17179869184 := by simp only [q11EdgeS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G017082T.hi = N3.frac (559961064785) 274877906944 := by simp only [q11EdgeS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (128 : Int) ≠ 0 := by decide +kernel
  have he25 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (83) * 6400000000000000000000 = (13037609512397641939609 : Int) * 50000000000000000000 * (128) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (83) 128 = N3.frac (13037609512397641939609) 6400000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G017082C001.lo)) = N3.frac (13037609512397641939609) 6400000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he31 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((13037609512397641939609 : Int) * 274877906944 - (559961064785 : Int) * 6400000000000000000000) * 26214400000000000000000000 = (-4514333078252161 : Int) * 6400000000000000000000 * 274877906944 := by decide +kernel
  have he33 : N3.frac (13037609512397641939609) 6400000000000000000000 - N3.frac (559961064785) 274877906944 = N3.frac (-4514333078252161) 26214400000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi)) = N3.frac (-4514333078252161) 26214400000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (32 : Int) ≠ 0 := by decide +kernel
  have he37 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (21) * 3200000000000000000000 = (6597344572538565800787 : Int) * 100000000000000000000 * (32) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (21) 32 = N3.frac (6597344572538565800787) 3200000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G017082C001.hi)) = N3.frac (6597344572538565800787) 3200000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have he43 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((6597344572538565800787 : Int) * 17179869184 - (34997566549 : Int) * 3200000000000000000000) * 1638400000000000000000000 = (40212385689764000549819 : Int) * 3200000000000000000000 * 17179869184 := by decide +kernel
  have he45 : N3.frac (6597344572538565800787) 3200000000000000000000 - N3.frac (34997566549) 17179869184 = N3.frac (40212385689764000549819) 1638400000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)) = N3.frac (40212385689764000549819) 1638400000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he50 : (7458005307251274053587410485544825751958257667 : Int) * (-4514333078252161) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) = (-33667920056304597794034580235885702759256854667824755237568387 : Int) * 2497125411818226941039067791360000000000000000 * (26214400000000000000000000) := rfl
  have he51 : N3.frac (7458005307251274053587410485544825751958257667) 2497125411818226941039067791360000000000000000 * N3.frac (-4514333078252161) 26214400000000000000000000 = N3.frac (-33667920056304597794034580235885702759256854667824755237568387) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi)))) = N3.frac (-33667920056304597794034580235885702759256854667824755237568387) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 88 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he56 : (7458005307251274053587410485544825751958257667 : Int) * (40212385689764000549819) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) = (299904185891495100834788397924020322916377596960111986536525272212273 : Int) * 2497125411818226941039067791360000000000000000 * (1638400000000000000000000) := rfl
  have he57 : N3.frac (7458005307251274053587410485544825751958257667) 2497125411818226941039067791360000000000000000 * N3.frac (40212385689764000549819) 1638400000000000000000000 = N3.frac (299904185891495100834788397924020322916377596960111986536525272212273) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))) = N3.frac (299904185891495100834788397924020322916377596960111986536525272212273) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4091290274722983020198408669364223999999999999999999999999999999999999 rfl
  have he61 : (-33667920056304597794034580235885702759256854667824755237568387 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) ≤ (299904185891495100834788397924020322916377596960111986536525272212273 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (63434159264978488656674671968803901456786814469108613245562127202376814042700202155255756224505603313446044921875 * 2 ^ 88) rfl
  have he62 : (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) ≤ (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))))) = N3.frac (-33667920056304597794034580235885702759256854667824755237568387) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he67 : (7458005328592182769267382400992348192018682243 : Int) * (-4514333078252161) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) = (-33667920152644567929188519598556049881740064355993756887077123 : Int) * 2497125411818226941039067791360000000000000000 * (26214400000000000000000000) := rfl
  have he68 : N3.frac (7458005328592182769267382400992348192018682243) 2497125411818226941039067791360000000000000000 * N3.frac (-4514333078252161) 26214400000000000000000000 = N3.frac (-33667920152644567929188519598556049881740064355993756887077123) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi)))) = N3.frac (-33667920152644567929188519598556049881740064355993756887077123) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 88 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he73 : (7458005328592182769267382400992348192018682243 : Int) * (40212385689764000549819) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) = (299904186749663953079757536473100780005418160198965784248171852164017 : Int) * 2497125411818226941039067791360000000000000000 * (1638400000000000000000000) := rfl
  have he74 : N3.frac (7458005328592182769267382400992348192018682243) 2497125411818226941039067791360000000000000000 * N3.frac (40212385689764000549819) 1638400000000000000000000 = N3.frac (299904186749663953079757536473100780005418160198965784248171852164017) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))) = N3.frac (299904186749663953079757536473100780005418160198965784248171852164017) ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4091290274722983020198408669364223999999999999999999999999999999999999 rfl
  have he78 : (-33667920152644567929188519598556049881740064355993756887077123 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 88 : Nat) : Int) ≤ (299904186749663953079757536473100780005418160198965784248171852164017 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (63434159446493859933441285097178122262440983878842380068587648450509567075411521472542590345256030559539794921875 * 2 ^ 88) rfl
  have he79 : (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) ≤ (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))))) = N3.frac (-33667920152644567929188519598556049881740064355993756887077123) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65460644395567728323174538709827583999999999999999999999999999999999999 rfl
  have he83 : (-33667920152644567929188519598556049881740064355993756887077123 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) ≤ (-33667920056304597794034580235885702759256854667824755237568387 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (9949865562263767495205088256013457371341685305512157531677437049086482147686183452606201171875 * 2 ^ 99) rfl
  have he84 : (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))) ≤ (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))) (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))) = N3.frac (-33667920152644567929188519598556049881740064355993756887077123) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-4514333078252161 : Int) * (-4514333078252161) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (20379203141401631570626701169921 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he89 : (N3.frac (-4514333078252161) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (20379203141401631570626701169921) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat) = N3.frac (20379203141401631570626701169921) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (1638400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (40212385689764000549819 : Int) * (40212385689764000549819) * ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) = (1617035962862336574273443071120705734300932761 : Int) * 1638400000000000000000000 * 1638400000000000000000000 := rfl
  have he94 : (N3.frac (40212385689764000549819) 1638400000000000000000000) ^ (2 : Nat) = N3.frac (1617035962862336574273443071120705734300932761) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat) = N3.frac (1617035962862336574273443071120705734300932761) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2684354559999999999999999999999999999999999999999 rfl
  have he98 : (20379203141401631570626701169921 : Int) * ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) ≤ (1617035962862336574273443071120705734300932761 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3764955240446926315005823969888925579237708160644615418277680873870849609375 * 2 ^ 68) rfl
  have he99 : ((((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ≤ ((((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)) := by simpa only [he90, he95] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)) = N3.frac (1617035962862336574273443071120705734300932761) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) := (max_eq_right he99).trans he95
  have he101 : (914474638117026467665674240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13219671857725007706903852522373199462890625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13219671857725007706903852522373199462890624)
  have he103 : (((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 39659015573175023120711557567119598388671875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 39659015573175023120711557567119598388671874)
  have he104 : ((-3010513619715018766287569084993566442394183973210411 : Int) * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) + (-33667920152644567929188519598556049881740064355993756887077123 : Int) * 914474638117026467665674240000000000000000000000000) * ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) = (-646502877142933082519502531356966170819972554922522961653914070661231369 : Int) * 914474638117026467665674240000000000000000000000000 * ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) := rfl
  have he105 : N3.frac (-3010513619715018766287569084993566442394183973210411) 914474638117026467665674240000000000000000000000000 + N3.frac (-33667920152644567929188519598556049881740064355993756887077123) ((13219671857725007706903852522373199462890625 * 2 ^ 92 : Nat) : Int) = N3.frac (-646502877142933082519502531356966170819972554922522961653914070661231369) ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G017082W.lo) + (min (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))) (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))))) = N3.frac (-646502877142933082519502531356966170819972554922522961653914070661231369) ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (1617035962862336574273443071120705734300932761) * ((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) = (17787395591485702317007873782327763077310260371 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (1617035962862336574273443071120705734300932761) ((9094947017729282379150390625 * 2 ^ 68 : Nat) : Int) = N3.frac (17787395591485702317007873782327763077310260371) ((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)))) = N3.frac (17787395591485702317007873782327763077310260371) ((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 39659015573175023120711557567119598388671875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 39659015573175023120711557567119598388671874)
  have he115 : (((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 991475389329375578017788939177989959716796875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 991475389329375578017788939177989959716796874)
  have he117 : ((-646502877142933082519502531356966170819972554922522961653914070661231369 : Int) * ((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) - (17787395591485702317007873782327763077310260371 : Int) * ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int)) * ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) = (-19415796357886982979700582220995876826127567266957793531239213381264292833 : Int) * ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) := rfl
  have he118 : N3.frac (-646502877142933082519502531356966170819972554922522961653914070661231369) ((39659015573175023120711557567119598388671875 * 2 ^ 92 : Nat) : Int) - N3.frac (17787395591485702317007873782327763077310260371) ((363797880709171295166015625 * 2 ^ 66 : Nat) : Int) = N3.frac (-19415796357886982979700582220995876826127567266957793531239213381264292833) ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G017082W.lo) + (min (min (((q11EdgeS005G017082D.lo) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.lo) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo)))))) (min (((q11EdgeS005G017082D.hi) * (((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))))) (((q11EdgeS005G017082D.hi) * (((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G017082C001.lo))) - (q11EdgeS005G017082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G017082C001.hi))) - (q11EdgeS005G017082T.lo))) ^ (2 : Nat)))))) = N3.frac (-19415796357886982979700582220995876826127567266957793531239213381264292833) ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C001 = N3.frac (-19415796357886982979700582220995876826127567266957793531239213381264292833) ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 128 := by decide +kernel
  have he124 : (0 : Int) * 128 ≤ (83 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G017082C001.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 128 := by decide +kernel
  have he127 : (0 : Int) < 32 := by decide +kernel
  have he128 : (83 : Int) * 32 ≤ (21 : Int) * 128 := by decide +kernel
  have he129 : (q11ConsumerS005G017082C001.lo) ≤ (q11ConsumerS005G017082C001.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 32 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (21 : Int) * 1 ≤ (1 : Int) * 32 := by decide +kernel
  have he134 : (q11ConsumerS005G017082C001.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4909548329667579624238090403237068799999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((991475389329375578017788939177989959716796875 * 2 ^ 92 : Nat) : Int) ≤ (-19415796357886982979700582220995876826127567266957793531239213381264292833 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6783274660409908467965454553975375686136216366521103234380393309367853583500 rfl
  have he138 : (q11ConsumerS005G017082C001.lower) ≤ (cellLower q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C001) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G017082C001_left : (if q11ConsumerS005G017082C001.lo = 0 then decide (q11ConsumerS005G017082C001.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G017082C001.lo = N3.frac (83) 128 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G017082C001.hi = N3.frac (21) 32 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G017082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 128 := by decide +kernel
  have he7 : (0 : Int) * 128 < (83 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G017082C001.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G017082C001_right : (if q11ConsumerS005G017082C001.hi = 1 then decide (q11ConsumerS005G017082C001.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G017082C001.lo = N3.frac (83) 128 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G017082C001.hi = N3.frac (21) 32 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G017082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G017082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 32 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (21 : Int) * 1 < (1 : Int) * 32 := by decide +kernel
  have he8 : (q11ConsumerS005G017082C001.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G017082C001_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082C001 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G017082C001 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G017082C001_main q11ConsumerS005G017082C001_left q11ConsumerS005G017082C001_right
theorem q11ConsumerS005G017082_positive : decide (0 < q11LiteralS005G017082T) = true := by
  have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11LiteralS005G017082T = N3.frac (811448663) 500000000 := by simp only [q11LiteralS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : (0 : Int) < 1 := by decide +kernel
  have he4 : (0 : Int) < 500000000 := by decide +kernel
  have he5 : (0 : Int) * 500000000 < (811448663 : Int) * 1 := by decide +kernel
  have he6 : ((0 : Rat)) < (q11LiteralS005G017082T) := by simpa only [he1, he2] using (N3.lt he3 he4 he5)
  exact q11DecideTrue082 he6
theorem q11ConsumerS005G017082_ok : q11CheckGrpFrom (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G017082 = true := by
  apply q11CheckGrpFromLiteral082_exact (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G017082 q11LiteralS005G017082T q11LiteralS005G017082C q11LiteralS005G017082S [q11ConsumerS005G017082C000, q11ConsumerS005G017082C001] q11EdgeS005G017082W q11EdgeS005G017082D q11EdgeS005G017082T q11ConsumerS005G017082_t q11ConsumerS005G017082_cells q11LiteralS005G017082C_exact q11LiteralS005G017082S_exact q11EdgeS005G017082WDI_exact q11EdgeS005G017082T_exact q11ConsumerS005G017082_positive
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G017082C000_ok
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G017082C001_ok
  exact q11AllCellsFromNil082_exact _ _ _ _

theorem q11ConsumerS005G018082_t : q11ConsumerS005G018082.t = q11LiteralS005G018082T := by
  have hBridge1 : q11ConsumerS005G018082.t = N3.frac (1715803371) (1000000000) := by simp only [q11ConsumerS005G018082, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G018082T = N3.frac (1715803371) (1000000000) := by simp only [q11LiteralS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1715803371 : Int) * 1000000000 = (1715803371 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11ConsumerS005G018082.t = q11LiteralS005G018082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11ConsumerS005G018082C000_main : decide (0 ≤ q11ConsumerS005G018082C000.lo ∧ q11ConsumerS005G018082C000.lo ≤ q11ConsumerS005G018082C000.hi ∧ q11ConsumerS005G018082C000.hi ≤ 1 ∧ q11ConsumerS005G018082C000.lower ≤ cellLower q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C000) = true := by
  have he1 : q11ConsumerS005G018082C000.lo = N3.frac (21) 32 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G018082C000.hi = N3.frac (85) 128 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G018082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G018082W.lo = N3.frac (-24982189693860956806774235439267892785318250542160033) 7940282955055895874864414720000000000000000000000000 := by simp only [q11EdgeS005G018082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G018082D.lo = N3.frac (48021579025602680583220046409858304162019625217) 16261699491954474751722321346560000000000000000 := by simp only [q11EdgeS005G018082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G018082D.hi = N3.frac (16007193036554447989540113831588933376985082031) 5420566497318158250574107115520000000000000000 := by simp only [q11EdgeS005G018082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G018082T.lo = N3.frac (286727051235) 137438953472 := by simp only [q11EdgeS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G018082T.hi = N3.frac (573454102471) 274877906944 := by simp only [q11EdgeS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (32 : Int) ≠ 0 := by decide +kernel
  have he25 : (1600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (21) * 1600000000000000000000 = (3298672286269282900383 : Int) * 50000000000000000000 * (32) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (21) 32 = N3.frac (3298672286269282900383) 1600000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G018082C000.lo)) = N3.frac (3298672286269282900383) 1600000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (1600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he31 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((3298672286269282900383 : Int) * 274877906944 - (573454102471 : Int) * 1600000000000000000000) * 26214400000000000000000000 = (-643398178203125356609303 : Int) * 1600000000000000000000 * 274877906944 := by decide +kernel
  have he33 : N3.frac (3298672286269282900383) 1600000000000000000000 - N3.frac (573454102471) 274877906944 = N3.frac (-643398178203125356609303) 26214400000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi)) = N3.frac (-643398178203125356609303) 26214400000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (128 : Int) ≠ 0 := by decide +kernel
  have he37 : (2560000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (85) * 2560000000000000000000 = (5340707511102648505399 : Int) * 100000000000000000000 * (128) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (85) 128 = N3.frac (5340707511102648505399) 2560000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G018082C000.hi)) = N3.frac (5340707511102648505399) 2560000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (2560000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have he43 : (2621440000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((5340707511102648505399 : Int) * 137438953472 - (286727051235 : Int) * 2560000000000000000000) * 2621440000000000000000000 = (-265256826955799 : Int) * 2560000000000000000000 * 137438953472 := by decide +kernel
  have he45 : N3.frac (5340707511102648505399) 2560000000000000000000 - N3.frac (286727051235) 137438953472 = N3.frac (-265256826955799) 2621440000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)) = N3.frac (-265256826955799) 2621440000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 172177440600424465417745523154735565185546875 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 172177440600424465417745523154735565185546874)
  have he50 : (48021579025602680583220046409858304162019625217 : Int) * (-643398178203125356609303) * ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) = (-30896996459510180403677125006235923776749957544993066978020745955593751 : Int) * 16261699491954474751722321346560000000000000000 * (26214400000000000000000000) := rfl
  have he51 : N3.frac (48021579025602680583220046409858304162019625217) 16261699491954474751722321346560000000000000000 * N3.frac (-643398178203125356609303) 26214400000000000000000000 = N3.frac (-30896996459510180403677125006235923776749957544993066978020745955593751) ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi)))) = N3.frac (-30896996459510180403677125006235923776749957544993066978020745955593751) ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (2621440000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((34435488120084893083549104630947113037109375 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 34435488120084893083549104630947113037109375 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34435488120084893083549104630947113037109374)
  have he56 : (48021579025602680583220046409858304162019625217 : Int) * (-265256826955799) * ((34435488120084893083549104630947113037109375 * 2 ^ 90 : Nat) : Int) = (-12738051677738516999688794869012846010256072794525177004783383 : Int) * 16261699491954474751722321346560000000000000000 * (2621440000000000000000000) := rfl
  have he57 : N3.frac (48021579025602680583220046409858304162019625217) 16261699491954474751722321346560000000000000000 * N3.frac (-265256826955799) 2621440000000000000000000 = N3.frac (-12738051677738516999688794869012846010256072794525177004783383) ((34435488120084893083549104630947113037109375 * 2 ^ 90 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))) = N3.frac (-12738051677738516999688794869012846010256072794525177004783383) ((34435488120084893083549104630947113037109375 * 2 ^ 90 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 426290695161891382931549620707262463999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((34435488120084893083549104630947113037109375 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42629069516189138293154962070726246399999999999999999999999999999999999 rfl
  have he61 : (-30896996459510180403677125006235923776749957544993066978020745955593751 : Int) * ((34435488120084893083549104630947113037109375 * 2 ^ 90 : Nat) : Int) ≤ (-12738051677738516999688794869012846010256072794525177004783383 : Int) * ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (1063953150141357547393812599245293933051471437136496840556578178812036586911113201279941372922621667385101318359375 * 2 ^ 90) rfl
  have he62 : (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) ≤ (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))))) = N3.frac (-30896996459510180403677125006235923776749957544993066978020745955593751) ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 57392480200141488472581841051578521728515625 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 57392480200141488472581841051578521728515624)
  have he67 : (16007193036554447989540113831588933376985082031 : Int) * (-643398178203125356609303) * ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) = (-10298998837864886028129946297167473301408375027714948385633219472734393 : Int) * 5420566497318158250574107115520000000000000000 * (26214400000000000000000000) := rfl
  have he68 : N3.frac (16007193036554447989540113831588933376985082031) 5420566497318158250574107115520000000000000000 * N3.frac (-643398178203125356609303) 26214400000000000000000000 = N3.frac (-10298998837864886028129946297167473301408375027714948385633219472734393) ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi)))) = N3.frac (-10298998837864886028129946297167473301408375027714948385633219472734393) ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (2621440000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((11478496040028297694516368210315704345703125 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11478496040028297694516368210315704345703125 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11478496040028297694516368210315704345703124)
  have he73 : (16007193036554447989540113831588933376985082031 : Int) * (-265256826955799) * ((11478496040028297694516368210315704345703125 * 2 ^ 90 : Nat) : Int) = (-4246017233345393947033196628600430264423395241681658026147769 : Int) * 5420566497318158250574107115520000000000000000 * (2621440000000000000000000) := rfl
  have he74 : N3.frac (16007193036554447989540113831588933376985082031) 5420566497318158250574107115520000000000000000 * N3.frac (-265256826955799) 2621440000000000000000000 = N3.frac (-4246017233345393947033196628600430264423395241681658026147769) ((11478496040028297694516368210315704345703125 * 2 ^ 90 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))) = N3.frac (-4246017233345393947033196628600430264423395241681658026147769) ((11478496040028297694516368210315704345703125 * 2 ^ 90 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142096898387297127643849873569087487999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((11478496040028297694516368210315704345703125 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14209689838729712764384987356908748799999999999999999999999999999999999 rfl
  have he78 : (-10298998837864886028129946297167473301408375027714948385633219472734393 : Int) * ((11478496040028297694516368210315704345703125 * 2 ^ 90 : Nat) : Int) ≤ (-4246017233345393947033196628600430264423395241681658026147769 : Int) * ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (118217016889309214263409120215160610990218419869546720131016695299787874517265172391593290376476943492889404296875 * 2 ^ 90) rfl
  have he79 : (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) ≤ (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))))) = N3.frac (-10298998837864886028129946297167473301408375027714948385633219472734393) ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142096898387297127643849873569087487999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 426290695161891382931549620707262463999999999999999999999999999999999999 rfl
  have he83 : (-10298998837864886028129946297167473301408375027714948385633219472734393 : Int) * ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) ≤ (-30896996459510180403677125006235923776749957544993066978020745955593751 : Int) * ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (776010578606324670921463291461478935541176366058376545035129862325197548357418228988535702228546142578125 * 2 ^ 93) rfl
  have he84 : (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))) ≤ (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))) (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))) = N3.frac (-10298998837864886028129946297167473301408375027714948385633219472734393) ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-643398178203125356609303 : Int) * (-643398178203125356609303) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (413961215715100652737311526597524513944986145809 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he89 : (N3.frac (-643398178203125356609303) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (413961215715100652737311526597524513944986145809) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat) = N3.frac (413961215715100652737311526597524513944986145809) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (2621440000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he93 : (-265256826955799 : Int) * (-265256826955799) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = (70361184246658694981499728401 : Int) * 2621440000000000000000000 * 2621440000000000000000000 := rfl
  have he94 : (N3.frac (-265256826955799) 2621440000000000000000000) ^ (2 : Nat) = N3.frac (70361184246658694981499728401) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat) = N3.frac (70361184246658694981499728401) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6871947673599999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he98 : (70361184246658694981499728401 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) ≤ (413961215715100652737311526597524513944986145809 : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (150598212972945710389901469873313550413518280296193552203476428985595703125 * 2 ^ 74) rfl
  have he99 : ((((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)) ≤ ((((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) := by simpa only [he95, he90] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)) = N3.frac (413961215715100652737311526597524513944986145809) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := (max_eq_left he99).trans he90
  have he101 : (7940282955055895874864414720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 57392480200141488472581841051578521728515625 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 57392480200141488472581841051578521728515624)
  have he103 : (((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 172177440600424465417745523154735565185546875 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 172177440600424465417745523154735565185546874)
  have he104 : ((-24982189693860956806774235439267892785318250542160033 : Int) * ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) + (-10298998837864886028129946297167473301408375027714948385633219472734393 : Int) * 7940282955055895874864414720000000000000000000000000) * ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) = (-1372118092983607926288938994729749841101428062964539981822909258418203179 : Int) * 7940282955055895874864414720000000000000000000000000 * ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) := rfl
  have he105 : N3.frac (-24982189693860956806774235439267892785318250542160033) 7940282955055895874864414720000000000000000000000000 + N3.frac (-10298998837864886028129946297167473301408375027714948385633219472734393) ((57392480200141488472581841051578521728515625 * 2 ^ 91 : Nat) : Int) = N3.frac (-1372118092983607926288938994729749841101428062964539981822909258418203179) ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G018082W.lo) + (min (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))) (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))))) = N3.frac (-1372118092983607926288938994729749841101428062964539981822909258418203179) ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (413961215715100652737311526597524513944986145809) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = (4553573372866107180110426792572769653394847603899 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (413961215715100652737311526597524513944986145809) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = N3.frac (4553573372866107180110426792572769653394847603899) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)))) = N3.frac (4553573372866107180110426792572769653394847603899) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 172177440600424465417745523154735565185546875 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 172177440600424465417745523154735565185546874)
  have he115 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4304436015010611635443638078868389129638671875 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4304436015010611635443638078868389129638671874)
  have he117 : ((-1372118092983607926288938994729749841101428062964539981822909258418203179 : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) - (4553573372866107180110426792572769653394847603899 : Int) * ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int)) * ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) = (-41364800183411513842158941992610219237235190270875470653976158150629498419 : Int) * ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := rfl
  have he118 : N3.frac (-1372118092983607926288938994729749841101428062964539981822909258418203179) ((172177440600424465417745523154735565185546875 * 2 ^ 91 : Nat) : Int) - N3.frac (4553573372866107180110426792572769653394847603899) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = N3.frac (-41364800183411513842158941992610219237235190270875470653976158150629498419) ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G018082W.lo) + (min (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo)))))) (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G018082C000.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G018082C000.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)))))) = N3.frac (-41364800183411513842158941992610219237235190270875470653976158150629498419) ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C000 = N3.frac (-41364800183411513842158941992610219237235190270875470653976158150629498419) ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 32 := by decide +kernel
  have he124 : (0 : Int) * 32 ≤ (21 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G018082C000.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 32 := by decide +kernel
  have he127 : (0 : Int) < 128 := by decide +kernel
  have he128 : (21 : Int) * 128 ≤ (85 : Int) * 32 := by decide +kernel
  have he129 : (q11ConsumerS005G018082C000.lo) ≤ (q11ConsumerS005G018082C000.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 128 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (85 : Int) * 1 ≤ (1 : Int) * 128 := by decide +kernel
  have he134 : (q11ConsumerS005G018082C000.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10657267379047284573288740517681561599999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) ≤ (-41364800183411513842158941992610219237235190270875470653976158150629498419 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15115361034514071960597408402587255795782404864562264673011920924685250790500 rfl
  have he138 : (q11ConsumerS005G018082C000.lower) ≤ (cellLower q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C000) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G018082C000_left : (if q11ConsumerS005G018082C000.lo = 0 then decide (q11ConsumerS005G018082C000.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G018082C000.lo = N3.frac (21) 32 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G018082C000.hi = N3.frac (85) 128 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G018082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 32 := by decide +kernel
  have he7 : (0 : Int) * 32 < (21 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G018082C000.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G018082C000_right : (if q11ConsumerS005G018082C000.hi = 1 then decide (q11ConsumerS005G018082C000.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G018082C000.lo = N3.frac (21) 32 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G018082C000.hi = N3.frac (85) 128 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G018082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G018082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 128 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (85 : Int) * 1 < (1 : Int) * 128 := by decide +kernel
  have he8 : (q11ConsumerS005G018082C000.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G018082C000_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C000 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G018082C000 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G018082C000_main q11ConsumerS005G018082C000_left q11ConsumerS005G018082C000_right
theorem q11ConsumerS005G018082C001_main : decide (0 ≤ q11ConsumerS005G018082C001.lo ∧ q11ConsumerS005G018082C001.lo ≤ q11ConsumerS005G018082C001.hi ∧ q11ConsumerS005G018082C001.hi ≤ 1 ∧ q11ConsumerS005G018082C001.lower ≤ cellLower q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C001) = true := by
  have he1 : q11ConsumerS005G018082C001.lo = N3.frac (85) 128 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G018082C001.hi = N3.frac (43) 64 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G018082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G018082W.lo = N3.frac (-24982189693860956806774235439267892785318250542160033) 7940282955055895874864414720000000000000000000000000 := by simp only [q11EdgeS005G018082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G018082D.lo = N3.frac (48021579025602680583220046409858304162019625217) 16261699491954474751722321346560000000000000000 := by simp only [q11EdgeS005G018082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G018082D.hi = N3.frac (16007193036554447989540113831588933376985082031) 5420566497318158250574107115520000000000000000 := by simp only [q11EdgeS005G018082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G018082T.lo = N3.frac (286727051235) 137438953472 := by simp only [q11EdgeS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G018082T.hi = N3.frac (573454102471) 274877906944 := by simp only [q11EdgeS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (128 : Int) ≠ 0 := by decide +kernel
  have he25 : (1280000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (85) * 1280000000000000000000 = (2670353755551324252691 : Int) * 50000000000000000000 * (128) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (85) 128 = N3.frac (2670353755551324252691) 1280000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G018082C001.lo)) = N3.frac (2670353755551324252691) 1280000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (1280000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he31 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((2670353755551324252691 : Int) * 274877906944 - (573454102471 : Int) * 1280000000000000000000) * 5242880000000000000000000 = (-549587140274539 : Int) * 1280000000000000000000 * 274877906944 := by decide +kernel
  have he33 : N3.frac (2670353755551324252691) 1280000000000000000000 - N3.frac (573454102471) 274877906944 = N3.frac (-549587140274539) 5242880000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi)) = N3.frac (-549587140274539) 5242880000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (64 : Int) ≠ 0 := by decide +kernel
  have he37 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (43) * 6400000000000000000000 = (13508848410436110925421 : Int) * 100000000000000000000 * (64) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (43) 64 = N3.frac (13508848410436110925421) 6400000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G018082C001.hi)) = N3.frac (13508848410436110925421) 6400000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have he43 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((13508848410436110925421 : Int) * 137438953472 - (286727051235 : Int) * 6400000000000000000000) * 13107200000000000000000000 = (321699086401310692840333 : Int) * 6400000000000000000000 * 137438953472 := by decide +kernel
  have he45 : N3.frac (13508848410436110925421) 6400000000000000000000 - N3.frac (286727051235) 137438953472 = N3.frac (321699086401310692840333) 13107200000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)) = N3.frac (321699086401310692840333) 13107200000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 34435488120084893083549104630947113037109375 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34435488120084893083549104630947113037109374)
  have he50 : (48021579025602680583220046409858304162019625217 : Int) * (-549587140274539) * ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) = (-26392042288148760282175371621697941510970551413219615267449963 : Int) * 16261699491954474751722321346560000000000000000 * (5242880000000000000000000) := rfl
  have he51 : N3.frac (48021579025602680583220046409858304162019625217) 16261699491954474751722321346560000000000000000 * N3.frac (-549587140274539) 5242880000000000000000000 = N3.frac (-26392042288148760282175371621697941510970551413219615267449963) ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi)))) = N3.frac (-26392042288148760282175371621697941510970551413219615267449963) ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (16261699491954474751722321346560000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((172177440600424465417745523154735565185546875 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 172177440600424465417745523154735565185546875 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 172177440600424465417745523154735565185546874)
  have he56 : (48021579025602680583220046409858304162019625217 : Int) * (321699086401310692840333) * ((172177440600424465417745523154735565185546875 * 2 ^ 90 : Nat) : Int) = (15448498100084726092823250896157775633983112271313485886797357881477261 : Int) * 16261699491954474751722321346560000000000000000 * (13107200000000000000000000) := rfl
  have he57 : N3.frac (48021579025602680583220046409858304162019625217) 16261699491954474751722321346560000000000000000 * N3.frac (321699086401310692840333) 13107200000000000000000000 = N3.frac (15448498100084726092823250896157775633983112271313485886797357881477261) ((172177440600424465417745523154735565185546875 * 2 ^ 90 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))) = N3.frac (15448498100084726092823250896157775633983112271313485886797357881477261) ((172177440600424465417745523154735565185546875 * 2 ^ 90 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85258139032378276586309924141452492799999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((172177440600424465417745523154735565185546875 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 213145347580945691465774810353631231999999999999999999999999999999999999 rfl
  have he61 : (-26392042288148760282175371621697941510970551413219615267449963 : Int) * ((172177440600424465417745523154735565185546875 * 2 ^ 90 : Nat) : Int) ≤ (15448498100084726092823250896157775633983112271313485886797357881477261 : Int) * ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (1063953150141357547397199267306055756248622687565237754232186433185845184588320344618210368207655847072601318359375 * 2 ^ 90) rfl
  have he62 : (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) ≤ (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))))) = N3.frac (-26392042288148760282175371621697941510970551413219615267449963) ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11478496040028297694516368210315704345703125 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11478496040028297694516368210315704345703124)
  have he67 : (16007193036554447989540113831588933376985082031 : Int) * (-549587140274539) * ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) = (-8797347444782473293912722672577756861518367236466788775708709 : Int) * 5420566497318158250574107115520000000000000000 * (5242880000000000000000000) := rfl
  have he68 : N3.frac (16007193036554447989540113831588933376985082031) 5420566497318158250574107115520000000000000000 * N3.frac (-549587140274539) 5242880000000000000000000 = N3.frac (-8797347444782473293912722672577756861518367236466788775708709) ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi)))) = N3.frac (-8797347444782473293912722672577756861518367236466788775708709) ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (5420566497318158250574107115520000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((57392480200141488472581841051578521728515625 * 2 ^ 90 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 57392480200141488472581841051578521728515625 90 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 57392480200141488472581841051578521728515624)
  have he73 : (16007193036554447989540113831588933376985082031 : Int) * (321699086401310692840333) * ((57392480200141488472581841051578521728515625 * 2 ^ 90 : Nat) : Int) = (5149499375708988235398211544305378580998933114508126961019380390356323 : Int) * 5420566497318158250574107115520000000000000000 * (13107200000000000000000000) := rfl
  have he74 : N3.frac (16007193036554447989540113831588933376985082031) 5420566497318158250574107115520000000000000000 * N3.frac (321699086401310692840333) 13107200000000000000000000 = N3.frac (5149499375708988235398211544305378580998933114508126961019380390356323) ((57392480200141488472581841051578521728515625 * 2 ^ 90 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))) = N3.frac (5149499375708988235398211544305378580998933114508126961019380390356323) ((57392480200141488472581841051578521728515625 * 2 ^ 90 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28419379677459425528769974713817497599999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((57392480200141488472581841051578521728515625 * 2 ^ 90 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71048449193648563821924936784543743999999999999999999999999999999999999 rfl
  have he78 : (-8797347444782473293912722672577756861518367236466788775708709 : Int) * ((57392480200141488472581841051578521728515625 * 2 ^ 90 : Nat) : Int) ≤ (5149499375708988235398211544305378580998933114508126961019380390356323 : Int) * ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (118217016889309214263785416667015067357631534979416397382186025537981564038311974404936862993054091930389404296875 * 2 ^ 90) rfl
  have he79 : (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) ≤ (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))))) = N3.frac (-8797347444782473293912722672577756861518367236466788775708709) ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28419379677459425528769974713817497599999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85258139032378276586309924141452492799999999999999999999999999999999999 rfl
  have he83 : (-8797347444782473293912722672577756861518367236466788775708709 : Int) * ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) ≤ (-26392042288148760282175371621697941510970551413219615267449963 : Int) * ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (132572782817049214929907976548461778823515439668534170579164771024336459231562912464141845703125 * 2 ^ 93) rfl
  have he84 : (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))) ≤ (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))) (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))) = N3.frac (-8797347444782473293912722672577756861518367236466788775708709) ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (5242880000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he88 : (-549587140274539 : Int) * (-549587140274539) * ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) = (302046024755145807732291662521 : Int) * 5242880000000000000000000 * 5242880000000000000000000 := rfl
  have he89 : (N3.frac (-549587140274539) 5242880000000000000000000) ^ (2 : Nat) = N3.frac (302046024755145807732291662521) ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat) = N3.frac (302046024755145807732291662521) ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (13107200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (321699086401310692840333 : Int) * (321699086401310692840333) * ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) = (103490302191437962338574012259264100187031550889 : Int) * 13107200000000000000000000 * 13107200000000000000000000 := rfl
  have he94 : (N3.frac (321699086401310692840333) 13107200000000000000000000) ^ (2 : Nat) = N3.frac (103490302191437962338574012259264100187031550889) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat) = N3.frac (103490302191437962338574012259264100187031550889) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27487790694399999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171798691839999999999999999999999999999999999999999 rfl
  have he98 : (302046024755145807732291662521 : Int) * ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) ≤ (103490302191437962338574012259264100187031550889 : Int) * ((363797880709171295166015625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (150598210444787343222977298922491611825838714332712697796523571014404296875 * 2 ^ 74) rfl
  have he99 : ((((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ≤ ((((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)) := by simpa only [he90, he95] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)) = N3.frac (103490302191437962338574012259264100187031550889) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) := (max_eq_right he99).trans he95
  have he101 : (7940282955055895874864414720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11478496040028297694516368210315704345703125 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11478496040028297694516368210315704345703124)
  have he103 : (((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 34435488120084893083549104630947113037109375 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34435488120084893083549104630947113037109374)
  have he104 : ((-24982189693860956806774235439267892785318250542160033 : Int) * ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) + (-8797347444782473293912722672577756861518367236466788775708709 : Int) * 7940282955055895874864414720000000000000000000000000) * ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) = (-268244219320394695975257251049387652257173858160834129042602286327126127 : Int) * 7940282955055895874864414720000000000000000000000000 * ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) := rfl
  have he105 : N3.frac (-24982189693860956806774235439267892785318250542160033) 7940282955055895874864414720000000000000000000000000 + N3.frac (-8797347444782473293912722672577756861518367236466788775708709) ((11478496040028297694516368210315704345703125 * 2 ^ 91 : Nat) : Int) = N3.frac (-268244219320394695975257251049387652257173858160834129042602286327126127) ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G018082W.lo) + (min (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))) (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))))) = N3.frac (-268244219320394695975257251049387652257173858160834129042602286327126127) ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (103490302191437962338574012259264100187031550889) * ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) = (1138393324105817585724314134851905102057347059779 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (103490302191437962338574012259264100187031550889) ((9094947017729282379150390625 * 2 ^ 74 : Nat) : Int) = N3.frac (1138393324105817585724314134851905102057347059779) ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)))) = N3.frac (1138393324105817585724314134851905102057347059779) ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 34435488120084893083549104630947113037109375 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34435488120084893083549104630947113037109374)
  have he115 : (((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4304436015010611635443638078868389129638671875 91 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4304436015010611635443638078868389129638671874)
  have he117 : ((-268244219320394695975257251049387652257173858160834129042602286327126127 : Int) * ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) - (1138393324105817585724314134851905102057347059779 : Int) * ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int)) * ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) = (-40592375155320310030545224149123131181753410697914552200039465895943646771 : Int) * ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) := rfl
  have he118 : N3.frac (-268244219320394695975257251049387652257173858160834129042602286327126127) ((34435488120084893083549104630947113037109375 * 2 ^ 91 : Nat) : Int) - N3.frac (1138393324105817585724314134851905102057347059779) ((363797880709171295166015625 * 2 ^ 72 : Nat) : Int) = N3.frac (-40592375155320310030545224149123131181753410697914552200039465895943646771) ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G018082W.lo) + (min (min (((q11EdgeS005G018082D.lo) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.lo) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo)))))) (min (((q11EdgeS005G018082D.hi) * (((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))))) (((q11EdgeS005G018082D.hi) * (((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G018082C001.lo))) - (q11EdgeS005G018082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G018082C001.hi))) - (q11EdgeS005G018082T.lo))) ^ (2 : Nat)))))) = N3.frac (-40592375155320310030545224149123131181753410697914552200039465895943646771) ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C001 = N3.frac (-40592375155320310030545224149123131181753410697914552200039465895943646771) ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 128 := by decide +kernel
  have he124 : (0 : Int) * 128 ≤ (85 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G018082C001.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 128 := by decide +kernel
  have he127 : (0 : Int) < 64 := by decide +kernel
  have he128 : (85 : Int) * 64 ≤ (43 : Int) * 128 := by decide +kernel
  have he129 : (q11ConsumerS005G018082C001.lo) ≤ (q11ConsumerS005G018082C001.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 64 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (43 : Int) * 1 ≤ (1 : Int) * 64 := by decide +kernel
  have he134 : (q11ConsumerS005G018082C001.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10657267379047284573288740517681561599999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((4304436015010611635443638078868389129638671875 * 2 ^ 91 : Nat) : Int) ≤ (-40592375155320310030545224149123131181753410697914552200039465895943646771 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15501573548559673866404267324330799823523294651042723899980267052028176614500 rfl
  have he138 : (q11ConsumerS005G018082C001.lower) ≤ (cellLower q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C001) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G018082C001_left : (if q11ConsumerS005G018082C001.lo = 0 then decide (q11ConsumerS005G018082C001.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G018082C001.lo = N3.frac (85) 128 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G018082C001.hi = N3.frac (43) 64 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G018082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 128 := by decide +kernel
  have he7 : (0 : Int) * 128 < (85 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G018082C001.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G018082C001_right : (if q11ConsumerS005G018082C001.hi = 1 then decide (q11ConsumerS005G018082C001.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G018082C001.lo = N3.frac (85) 128 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G018082C001.hi = N3.frac (43) 64 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G018082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G018082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 64 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (43 : Int) * 1 < (1 : Int) * 64 := by decide +kernel
  have he8 : (q11ConsumerS005G018082C001.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G018082C001_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082C001 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G018082C001 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G018082C001_main q11ConsumerS005G018082C001_left q11ConsumerS005G018082C001_right
theorem q11ConsumerS005G018082_positive : decide (0 < q11LiteralS005G018082T) = true := by
  have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11LiteralS005G018082T = N3.frac (1715803371) 1000000000 := by simp only [q11LiteralS005G018082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : (0 : Int) < 1 := by decide +kernel
  have he4 : (0 : Int) < 1000000000 := by decide +kernel
  have he5 : (0 : Int) * 1000000000 < (1715803371 : Int) * 1 := by decide +kernel
  have he6 : ((0 : Rat)) < (q11LiteralS005G018082T) := by simpa only [he1, he2] using (N3.lt he3 he4 he5)
  exact q11DecideTrue082 he6
theorem q11ConsumerS005G018082_ok : q11CheckGrpFrom (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G018082 = true := by
  apply q11CheckGrpFromLiteral082_exact (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G018082 q11LiteralS005G018082T q11LiteralS005G018082C q11LiteralS005G018082S [q11ConsumerS005G018082C000, q11ConsumerS005G018082C001] q11EdgeS005G018082W q11EdgeS005G018082D q11EdgeS005G018082T q11ConsumerS005G018082_t q11ConsumerS005G018082_cells q11LiteralS005G018082C_exact q11LiteralS005G018082S_exact q11EdgeS005G018082WDI_exact q11EdgeS005G018082T_exact q11ConsumerS005G018082_positive
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G018082C000_ok
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G018082C001_ok
  exact q11AllCellsFromNil082_exact _ _ _ _

theorem q11ConsumerS005G019082_t : q11ConsumerS005G019082.t = q11LiteralS005G019082T := by
  have hBridge1 : q11ConsumerS005G019082.t = N3.frac (1816880088) (1000000000) := by simp only [q11ConsumerS005G019082, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G019082T = N3.frac (227110011) (125000000) := by simp only [q11LiteralS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1816880088 : Int) * 125000000 = (227110011 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11ConsumerS005G019082.t = q11LiteralS005G019082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11ConsumerS005G019082C000_main : decide (0 ≤ q11ConsumerS005G019082C000.lo ∧ q11ConsumerS005G019082C000.lo ≤ q11ConsumerS005G019082C000.hi ∧ q11ConsumerS005G019082C000.hi ≤ 1 ∧ q11ConsumerS005G019082C000.lower ≤ cellLower q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C000) = true := by
  have he1 : q11ConsumerS005G019082C000.lo = N3.frac (43) 64 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G019082C000.hi = N3.frac (87) 128 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G019082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G019082W.lo = N3.frac (-67700624200742816679595898223220874583118063548483) 22549906085227463935262720000000000000000000000000 := by simp only [q11EdgeS005G019082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G019082D.lo = N3.frac (538183029179174875470105745731054556266284281) 184728830650183384557672202240000000000000000 := by simp only [q11EdgeS005G019082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G019082D.hi = N3.frac (1614549090016390998766029493043328788612115947) 554186491950550153673016606720000000000000000 := by simp only [q11EdgeS005G019082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G019082T.lo = N3.frac (9171049065) 4294967296 := by simp only [q11EdgeS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G019082T.hi = N3.frac (586947140161) 274877906944 := by simp only [q11EdgeS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (64 : Int) ≠ 0 := by decide +kernel
  have he25 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (43) * 3200000000000000000000 = (6754424205218055462689 : Int) * 50000000000000000000 * (64) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (43) 64 = N3.frac (6754424205218055462689) 3200000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G019082C000.lo)) = N3.frac (6754424205218055462689) 3200000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (3200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he31 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((6754424205218055462689 : Int) * 274877906944 - (586947140161 : Int) * 3200000000000000000000) * 26214400000000000000000000 = (-643398176818197706292337 : Int) * 3200000000000000000000 * 274877906944 := by decide +kernel
  have he33 : N3.frac (6754424205218055462689) 3200000000000000000000 - N3.frac (586947140161) 274877906944 = N3.frac (-643398176818197706292337) 26214400000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi)) = N3.frac (-643398176818197706292337) 26214400000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (128 : Int) ≠ 0 := by decide +kernel
  have he37 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (87) * 12800000000000000000000 = (27331856086231201174689 : Int) * 100000000000000000000 * (128) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (87) 128 = N3.frac (27331856086231201174689) 12800000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G019082C000.hi)) = N3.frac (27331856086231201174689) 12800000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (12800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have he43 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((27331856086231201174689 : Int) * 4294967296 - (9171049065 : Int) * 12800000000000000000000) * 409600000000000000000000 = (-19806884675577 : Int) * 12800000000000000000000 * 4294967296 := by decide +kernel
  have he45 : N3.frac (27331856086231201174689) 12800000000000000000000 - N3.frac (9171049065) 4294967296 = N3.frac (-19806884675577) 409600000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)) = N3.frac (-19806884675577) 409600000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he50 : (538183029179174875470105745731054556266284281 : Int) * (-643398176818197706292337) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) = (-346265979768376012102355937614108926363089110980572475673276133854697 : Int) * 184728830650183384557672202240000000000000000 * (26214400000000000000000000) := rfl
  have he51 : N3.frac (538183029179174875470105745731054556266284281) 184728830650183384557672202240000000000000000 * N3.frac (-643398176818197706292337) 26214400000000000000000000 = N3.frac (-346265979768376012102355937614108926363089110980572475673276133854697) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi)))) = N3.frac (-346265979768376012102355937614108926363089110980572475673276133854697) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 86 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he56 : (538183029179174875470105745731054556266284281 : Int) * (-19806884675577) * ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) = (-10659729193304608277930254818896122177386409823497939705137 : Int) * 184728830650183384557672202240000000000000000 * (409600000000000000000000) := rfl
  have he57 : N3.frac (538183029179174875470105745731054556266284281) 184728830650183384557672202240000000000000000 * N3.frac (-19806884675577) 409600000000000000000000 = N3.frac (-10659729193304608277930254818896122177386409823497939705137) ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))) = N3.frac (-10659729193304608277930254818896122177386409823497939705137) ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842555458196167316148642178400255999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75664929034315114314822534037503999999999999999999999999999999999999 rfl
  have he61 : (-346265979768376012102355937614108926363089110980572475673276133854697 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) ≤ (-10659729193304608277930254818896122177386409823497939705137 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (338629528450193992600039601821304815285263870817144815069103955179334258108489943223088630475103855133056640625 * 2 ^ 86) rfl
  have he62 : (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) ≤ (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))))) = N3.frac (-346265979768376012102355937614108926363089110980572475673276133854697) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he67 : (1614549090016390998766029493043328788612115947 : Int) * (-643398176818197706292337) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) = (-346265980300008713618890893834606096301328103051437490572639240532713 : Int) * 554186491950550153673016606720000000000000000 * (26214400000000000000000000) := rfl
  have he68 : N3.frac (1614549090016390998766029493043328788612115947) 554186491950550153673016606720000000000000000 * N3.frac (-643398176818197706292337) 26214400000000000000000000 = N3.frac (-346265980300008713618890893834606096301328103051437490572639240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi)))) = N3.frac (-346265980300008713618890893834606096301328103051437490572639240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 86 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he73 : (1614549090016390998766029493043328788612115947 : Int) * (-19806884675577) * ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) = (-10659729209670815065735423694215309037211211526995534375473 : Int) * 554186491950550153673016606720000000000000000 * (409600000000000000000000) := rfl
  have he74 : N3.frac (1614549090016390998766029493043328788612115947) 554186491950550153673016606720000000000000000 * N3.frac (-19806884675577) 409600000000000000000000 = N3.frac (-10659729209670815065735423694215309037211211526995534375473) ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))) = N3.frac (-10659729209670815065735423694215309037211211526995534375473) ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842555458196167316148642178400255999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75664929034315114314822534037503999999999999999999999999999999999999 rfl
  have he78 : (-346265980300008713618890893834606096301328103051437490572639240532713 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) ≤ (-10659729209670815065735423694215309037211211526995534375473 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (338629528970102217900342511733981148060483865352152404760321034755488944941495167082190164364874362945556640625 * 2 ^ 86) rfl
  have he79 : (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) ≤ (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))))) = N3.frac (-346265980300008713618890893834606096301328103051437490572639240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842555458196167316148642178400255999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842555458196167316148642178400255999999999999999999999999999999999999 rfl
  have he83 : (-346265980300008713618890893834606096301328103051437490572639240532713 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) ≤ (-346265979768376012102355937614108926363089110980572475673276133854697 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (2030891509080626030630603412797719652443010975076276898780588094163147773084347136318683624267578125 * 2 ^ 100) rfl
  have he84 : (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))) ≤ (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))) (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))) = N3.frac (-346265980300008713618890893834606096301328103051437490572639240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-643398176818197706292337 : Int) * (-643398176818197706292337) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (413961213932980800341194183736665361643304921569 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he89 : (N3.frac (-643398176818197706292337) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (413961213932980800341194183736665361643304921569) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat) = N3.frac (413961213932980800341194183736665361643304921569) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (-19806884675577 : Int) * (-19806884675577) * ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) = (392312680551607000540282929 : Int) * 409600000000000000000000 * 409600000000000000000000 := rfl
  have he94 : (N3.frac (-19806884675577) 409600000000000000000000) ^ (2 : Nat) = N3.frac (392312680551607000540282929) ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat) = N3.frac (392312680551607000540282929) ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167772159999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he98 : (392312680551607000540282929 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) ≤ (413961213932980800341194183736665361643304921569 : Int) * ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3764955308115357172339658465691928426443210304432795965112745761871337890625 * 2 ^ 64) rfl
  have he99 : ((((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)) ≤ ((((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) := by simpa only [he95, he90] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)) = N3.frac (413961213932980800341194183736665361643304921569) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := (max_eq_left he99).trans he90
  have he101 : (22549906085227463935262720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he103 : (((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he104 : ((-67700624200742816679595898223220874583118063548483 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) + (-346265980300008713618890893834606096301328103051437490572639240532713 : Int) * 22549906085227463935262720000000000000000000000000) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) = (-14884864323348835540908275562058514302251813935430647261171039240532713 : Int) * 22549906085227463935262720000000000000000000000000 * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := rfl
  have he105 : N3.frac (-67700624200742816679595898223220874583118063548483) 22549906085227463935262720000000000000000000000000 + N3.frac (-346265980300008713618890893834606096301328103051437490572639240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) = N3.frac (-14884864323348835540908275562058514302251813935430647261171039240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G019082W.lo) + (min (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))) (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))))) = N3.frac (-14884864323348835540908275562058514302251813935430647261171039240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he111 : (1100 : Int) * (413961213932980800341194183736665361643304921569) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = (4553573353262788803753136021103318978076354137259 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (413961213932980800341194183736665361643304921569) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = N3.frac (4553573353262788803753136021103318978076354137259) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)))) = N3.frac (4553573353262788803753136021103318978076354137259) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := by simpa only [he107, he100] using he112
  have he114 : (((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he115 : (((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 363797880709171295166015625 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 363797880709171295166015624)
  have he116 : (((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 24448657166947712903493084013462066650390625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 24448657166947712903493084013462066650390624)
  have he117 : ((-14884864323348835540908275562058514302251813935430647261171039240532713 : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) - (4553573353262788803753136021103318978076354137259 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int)) * ((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) = (-452342429543306974119787612974787273181211276218710978033533545086056641 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) * ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) := rfl
  have he118 : N3.frac (-14884864323348835540908275562058514302251813935430647261171039240532713) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) - N3.frac (4553573353262788803753136021103318978076354137259) ((363797880709171295166015625 * 2 ^ 74 : Nat) : Int) = N3.frac (-452342429543306974119787612974787273181211276218710978033533545086056641) ((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G019082W.lo) + (min (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo)))))) (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G019082C000.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G019082C000.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)))))) = N3.frac (-452342429543306974119787612974787273181211276218710978033533545086056641) ((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C000 = N3.frac (-452342429543306974119787612974787273181211276218710978033533545086056641) ((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 64 := by decide +kernel
  have he124 : (0 : Int) * 64 ≤ (43 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G019082C000.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 64 := by decide +kernel
  have he127 : (0 : Int) < 128 := by decide +kernel
  have he128 : (43 : Int) * 128 ≤ (87 : Int) * 64 := by decide +kernel
  have he129 : (q11ConsumerS005G019082C000.lo) ≤ (q11ConsumerS005G019082C000.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 128 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (87 : Int) * 1 ≤ (1 : Int) * 128 := by decide +kernel
  have he134 : (q11ConsumerS005G019082C000.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121063886454904182903716054460006399999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((24448657166947712903493084013462066650390625 * 2 ^ 92 : Nat) : Int) ≤ (-452342429543306974119787612974787273181211276218710978033533545086056641 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180482379830369663313688420443767861009394361890644510983233227456971679500 rfl
  have he138 : (q11ConsumerS005G019082C000.lower) ≤ (cellLower q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C000) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G019082C000_left : (if q11ConsumerS005G019082C000.lo = 0 then decide (q11ConsumerS005G019082C000.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G019082C000.lo = N3.frac (43) 64 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G019082C000.hi = N3.frac (87) 128 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G019082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 64 := by decide +kernel
  have he7 : (0 : Int) * 64 < (43 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G019082C000.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G019082C000_right : (if q11ConsumerS005G019082C000.hi = 1 then decide (q11ConsumerS005G019082C000.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G019082C000.lo = N3.frac (43) 64 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G019082C000.hi = N3.frac (87) 128 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G019082C000.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G019082C000, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 128 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (87 : Int) * 1 < (1 : Int) * 128 := by decide +kernel
  have he8 : (q11ConsumerS005G019082C000.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G019082C000_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C000 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G019082C000 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G019082C000_main q11ConsumerS005G019082C000_left q11ConsumerS005G019082C000_right
theorem q11ConsumerS005G019082C001_main : decide (0 ≤ q11ConsumerS005G019082C001.lo ∧ q11ConsumerS005G019082C001.lo ≤ q11ConsumerS005G019082C001.hi ∧ q11ConsumerS005G019082C001.hi ≤ 1 ∧ q11ConsumerS005G019082C001.lower ≤ cellLower q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C001) = true := by
  have he1 : q11ConsumerS005G019082C001.lo = N3.frac (87) 128 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G019082C001.hi = N3.frac (11) 16 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G019082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : q11EdgeS005G019082W.lo = N3.frac (-67700624200742816679595898223220874583118063548483) 22549906085227463935262720000000000000000000000000 := by simp only [q11EdgeS005G019082W, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : q11EdgeS005G019082D.lo = N3.frac (538183029179174875470105745731054556266284281) 184728830650183384557672202240000000000000000 := by simp only [q11EdgeS005G019082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he6 : q11EdgeS005G019082D.hi = N3.frac (1614549090016390998766029493043328788612115947) 554186491950550153673016606720000000000000000 := by simp only [q11EdgeS005G019082D, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he7 : q11EdgeS005G019082T.lo = N3.frac (9171049065) 4294967296 := by simp only [q11EdgeS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he8 : q11EdgeS005G019082T.hi = N3.frac (586947140161) 274877906944 := by simp only [q11EdgeS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he9 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he10 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he9
  have he11 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he12 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he13 : (314159265358979323846 : Int) * 50000000000000000000 = (157079632679489661923 : Int) * 100000000000000000000 := by decide +kernel
  have he14 : N3.frac 314159265358979323846 100000000000000000000 = N3.frac 157079632679489661923 50000000000000000000 := N3.eq he11 he12 he13
  have he15 : PI.lo = N3.frac (157079632679489661923) 50000000000000000000 := by simpa only [PI, he10, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he14
  have he16 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have he17 : (10 : Rat) ^ 20 = (100000000000000000000 : Rat) := by exact_mod_cast he16
  have he18 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he19 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he20 : (314159265358979323847 : Int) * 100000000000000000000 = (314159265358979323847 : Int) * 100000000000000000000 := by decide +kernel
  have he21 : N3.frac 314159265358979323847 100000000000000000000 = N3.frac 314159265358979323847 100000000000000000000 := N3.eq he18 he19 he20
  have he22 : PI.hi = N3.frac (314159265358979323847) 100000000000000000000 := by simpa only [PI, he17, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using he21
  have he23 : (50000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he24 : (128 : Int) ≠ 0 := by decide +kernel
  have he25 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he26 : (157079632679489661923 : Int) * (87) * 6400000000000000000000 = (13665928043115600587301 : Int) * 50000000000000000000 * (128) := by decide +kernel
  have he27 : N3.frac (157079632679489661923) 50000000000000000000 * N3.frac (87) 128 = N3.frac (13665928043115600587301) 6400000000000000000000 := N3.mul he23 he24 he25 he26
  have he28 : ((PI.lo) * (q11ConsumerS005G019082C001.lo)) = N3.frac (13665928043115600587301) 6400000000000000000000 := by simpa only [he15, he1] using he27
  have he29 : (6400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have he31 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he32 : ((13665928043115600587301 : Int) * 274877906944 - (586947140161 : Int) * 6400000000000000000000) * 26214400000000000000000000 = (-1363008051055729 : Int) * 6400000000000000000000 * 274877906944 := by decide +kernel
  have he33 : N3.frac (13665928043115600587301) 6400000000000000000000 - N3.frac (586947140161) 274877906944 = N3.frac (-1363008051055729) 26214400000000000000000000 := N3.sub he29 he30 he31 he32
  have he34 : ((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi)) = N3.frac (-1363008051055729) 26214400000000000000000000 := by simpa only [he28, he8] using he33
  have he35 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he36 : (16 : Int) ≠ 0 := by decide +kernel
  have he37 : (1600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he38 : (314159265358979323847 : Int) * (11) * 1600000000000000000000 = (3455751918948772562317 : Int) * 100000000000000000000 * (16) := by decide +kernel
  have he39 : N3.frac (314159265358979323847) 100000000000000000000 * N3.frac (11) 16 = N3.frac (3455751918948772562317) 1600000000000000000000 := N3.mul he35 he36 he37 he38
  have he40 : ((PI.hi) * (q11ConsumerS005G019082C001.hi)) = N3.frac (3455751918948772562317) 1600000000000000000000 := by simpa only [he22, he2] using he39
  have he41 : (1600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he42 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have he43 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he44 : ((3455751918948772562317 : Int) * 4294967296 - (9171049065 : Int) * 1600000000000000000000) * 409600000000000000000000 = (10053096471680453687527 : Int) * 1600000000000000000000 * 4294967296 := by decide +kernel
  have he45 : N3.frac (3455751918948772562317) 1600000000000000000000 - N3.frac (9171049065) 4294967296 = N3.frac (10053096471680453687527) 409600000000000000000000 := N3.sub he41 he42 he43 he44
  have he46 : ((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)) = N3.frac (10053096471680453687527) 409600000000000000000000 := by simpa only [he40, he7] using he45
  have he47 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have he48 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he49 : (((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he50 : (538183029179174875470105745731054556266284281 : Int) * (-1363008051055729) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) = (-733547801712775678835802777887859764015023914223910087695849 : Int) * 184728830650183384557672202240000000000000000 * (26214400000000000000000000) := rfl
  have he51 : N3.frac (538183029179174875470105745731054556266284281) 184728830650183384557672202240000000000000000 * N3.frac (-1363008051055729) 26214400000000000000000000 = N3.frac (-733547801712775678835802777887859764015023914223910087695849) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := N3.mul he47 he48 he49 he50
  have he52 : ((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi)))) = N3.frac (-733547801712775678835802777887859764015023914223910087695849) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := by simpa only [he5, he34] using he51
  have he53 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have he54 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he55 : (((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 977946286677908516139723360538482666015625 86 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 977946286677908516139723360538482666015624)
  have he56 : (538183029179174875470105745731054556266284281 : Int) * (10053096471680453687527) * ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) = (5410405911759461594049805122414512347044379752813680194948925863087 : Int) * 184728830650183384557672202240000000000000000 * (409600000000000000000000) := rfl
  have he57 : N3.frac (538183029179174875470105745731054556266284281) 184728830650183384557672202240000000000000000 * N3.frac (10053096471680453687527) 409600000000000000000000 = N3.frac (5410405911759461594049805122414512347044379752813680194948925863087) ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := N3.mul he53 he54 he55 he56
  have he58 : ((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))) = N3.frac (5410405911759461594049805122414512347044379752813680194948925863087) ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := by simpa only [he5, he46] using he57
  have he59 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842555458196167316148642178400255999999999999999999999999999999999999 rfl
  have he60 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75664929034315114314822534037503999999999999999999999999999999999999 rfl
  have he61 : (-733547801712775678835802777887859764015023914223910087695849 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 86 : Nat) : Int) ≤ (5410405911759461594049805122414512347044379752813680194948925863087 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (338629528450193992601117493087739564841452928450263154007166055683461294310277474628775962628424167633056640625 * 2 ^ 86) rfl
  have he62 : (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) ≤ (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))))) := by simpa only [he52, he58] using (N3.le he59 he60 he61)
  have he63 : min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))))) = N3.frac (-733547801712775678835802777887859764015023914223910087695849) ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := (min_eq_left he62).trans he52
  have he64 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have he65 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he66 : (((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2933838860033725548419170081615447998046875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2933838860033725548419170081615447998046874)
  have he67 : (1614549090016390998766029493043328788612115947 : Int) * (-1363008051055729) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) = (-2200643408517041859519552718291737688336202821967053906610363 : Int) * 554186491950550153673016606720000000000000000 * (26214400000000000000000000) := rfl
  have he68 : N3.frac (1614549090016390998766029493043328788612115947) 554186491950550153673016606720000000000000000 * N3.frac (-1363008051055729) 26214400000000000000000000 = N3.frac (-2200643408517041859519552718291737688336202821967053906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := N3.mul he64 he65 he66 he67
  have he69 : ((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi)))) = N3.frac (-2200643408517041859519552718291737688336202821967053906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := by simpa only [he6, he34] using he68
  have he70 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have he71 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he72 : (((2933838860033725548419170081615447998046875 * 2 ^ 86 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2933838860033725548419170081615447998046875 86 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2933838860033725548419170081615447998046874)
  have he73 : (1614549090016390998766029493043328788612115947 : Int) * (10053096471680453687527) * ((2933838860033725548419170081615447998046875 * 2 ^ 86 : Nat) : Int) = (16231217760198667563845951967178402970130939282426715217606231693069 : Int) * 554186491950550153673016606720000000000000000 * (409600000000000000000000) := rfl
  have he74 : N3.frac (1614549090016390998766029493043328788612115947) 554186491950550153673016606720000000000000000 * N3.frac (10053096471680453687527) 409600000000000000000000 = N3.frac (16231217760198667563845951967178402970130939282426715217606231693069) ((2933838860033725548419170081615447998046875 * 2 ^ 86 : Nat) : Int) := N3.mul he70 he71 he72 he73
  have he75 : ((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))) = N3.frac (16231217760198667563845951967178402970130939282426715217606231693069) ((2933838860033725548419170081615447998046875 * 2 ^ 86 : Nat) : Int) := by simpa only [he6, he46] using he74
  have he76 : (0 : Int) < ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14527666374588501948445926535200767999999999999999999999999999999999999 rfl
  have he77 : (0 : Int) < ((2933838860033725548419170081615447998046875 * 2 ^ 86 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226994787102945342944467602112511999999999999999999999999999999999999 rfl
  have he78 : (-2200643408517041859519552718291737688336202821967053906610363 : Int) * ((2933838860033725548419170081615447998046875 * 2 ^ 86 : Nat) : Int) ≤ (16231217760198667563845951967178402970130939282426715217606231693069 : Int) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3047665760730919961112783627018637352069770650776929453517993914464715469781982923170682624913752079010009765625 * 2 ^ 86) rfl
  have he79 : (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) ≤ (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))))) := by simpa only [he69, he75] using (N3.le he76 he77 he78)
  have he80 : min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))))) = N3.frac (-2200643408517041859519552718291737688336202821967053906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := (min_eq_left he79).trans he69
  have he81 : (0 : Int) < ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14527666374588501948445926535200767999999999999999999999999999999999999 rfl
  have he82 : (0 : Int) < ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842555458196167316148642178400255999999999999999999999999999999999999 rfl
  have he83 : (-2200643408517041859519552718291737688336202821967053906610363 : Int) * ((977946286677908516139723360538482666015625 * 2 ^ 92 : Nat) : Int) ≤ (-733547801712775678835802777887859764015023914223910087695849 : Int) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (12907037558235677679571538413304989780492822452112384066000617223195149563252925872802734375 * 2 ^ 100) rfl
  have he84 : (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))) ≤ (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))) := by simpa only [he80, he63] using (N3.le he81 he82 he83)
  have he85 : min (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))) (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))) = N3.frac (-2200643408517041859519552718291737688336202821967053906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := (min_eq_right he84).trans he80
  have he86 : (26214400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he87 : (((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he88 : (-1363008051055729 : Int) * (-1363008051055729) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) = (1857790947242736752351463721441 : Int) * 26214400000000000000000000 * 26214400000000000000000000 := rfl
  have he89 : (N3.frac (-1363008051055729) 26214400000000000000000000) ^ (2 : Nat) = N3.frac (1857790947242736752351463721441) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := N3.square he86 he87 he88
  have he90 : (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat) = N3.frac (1857790947242736752351463721441) ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := by simpa only [he34] using he89
  have he91 : (409600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he92 : (((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he93 : (10053096471680453687527 : Int) * (10053096471680453687527) * ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) = (101064748668913986970976258055303092155375729 : Int) * 409600000000000000000000 * 409600000000000000000000 := rfl
  have he94 : (N3.frac (10053096471680453687527) 409600000000000000000000) ^ (2 : Nat) = N3.frac (101064748668913986970976258055303092155375729) ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := N3.square he91 he92 he93
  have he95 : (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat) = N3.frac (101064748668913986970976258055303092155375729) ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := by simpa only [he46] using he94
  have he96 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687194767359999999999999999999999999999999999999999 rfl
  have he97 : (0 : Int) < ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167772159999999999999999999999999999999999999999 rfl
  have he98 : (1857790947242736752351463721441 : Int) * ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) ≤ (101064748668913986970976258055303092155375729 : Int) * ((9094947017729282379150390625 * 2 ^ 76 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ (3764955277327969168030247653876219493367491527742458856664597988128662109375 * 2 ^ 64) rfl
  have he99 : ((((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ≤ ((((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)) := by simpa only [he90, he95] using (N3.le he96 he97 he98)
  have he100 : max ((((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)) = N3.frac (101064748668913986970976258055303092155375729) ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) := (max_eq_right he99).trans he95
  have he101 : (22549906085227463935262720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he102 : (((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2933838860033725548419170081615447998046875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2933838860033725548419170081615447998046874)
  have he103 : (((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2933838860033725548419170081615447998046875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2933838860033725548419170081615447998046874)
  have he104 : ((-67700624200742816679595898223220874583118063548483 : Int) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) + (-2200643408517041859519552718291737688336202821967053906610363 : Int) * 22549906085227463935262720000000000000000000000000) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) = (-43615795031347123890385195864191277336143195185473832133762253906610363 : Int) * 22549906085227463935262720000000000000000000000000 * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := rfl
  have he105 : N3.frac (-67700624200742816679595898223220874583118063548483) 22549906085227463935262720000000000000000000000000 + N3.frac (-2200643408517041859519552718291737688336202821967053906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) = N3.frac (-43615795031347123890385195864191277336143195185473832133762253906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := N3.add he101 he102 he103 he104
  have he106 : ((q11EdgeS005G019082W.lo) + (min (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))) (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))))) = N3.frac (-43615795031347123890385195864191277336143195185473832133762253906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) := by simpa only [he4, he85] using he105
  have he107 : (1100 : Rat) = N3.frac (1100) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he108 : (1 : Int) ≠ 0 := by decide +kernel
  have he109 : (((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9094947017729282379150390625 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9094947017729282379150390624)
  have he110 : (1677721600000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he111 : (1100 : Int) * (101064748668913986970976258055303092155375729) * 1677721600000000000000000000000000000000000000 = (1111712235358053856680738838608334013709133019 : Int) * 1 * (((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int)) := rfl
  have he112 : N3.frac (1100) 1 * N3.frac (101064748668913986970976258055303092155375729) ((9094947017729282379150390625 * 2 ^ 64 : Nat) : Int) = N3.frac (1111712235358053856680738838608334013709133019) 1677721600000000000000000000000000000000000000 := N3.mul he108 he109 he110 he111
  have he113 : (((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)))) = N3.frac (1111712235358053856680738838608334013709133019) 1677721600000000000000000000000000000000000000 := by simpa only [he107, he100] using he112
  have he114 : (((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 2933838860033725548419170081615447998046875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2933838860033725548419170081615447998046874)
  have he115 : (1677721600000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have he116 : (((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 73345971500843138710479252040386199951171875 92 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 73345971500843138710479252040386199951171874)
  have he117 : ((-43615795031347123890385195864191277336143195185473832133762253906610363 : Int) * 1677721600000000000000000000000000000000000000 - (1111712235358053856680738838608334013709133019 : Int) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int)) * ((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) = (-1331057338194453187721616796524964642955097294402807327846665946306075203 : Int) * ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) * 1677721600000000000000000000000000000000000000 := rfl
  have he118 : N3.frac (-43615795031347123890385195864191277336143195185473832133762253906610363) ((2933838860033725548419170081615447998046875 * 2 ^ 92 : Nat) : Int) - N3.frac (1111712235358053856680738838608334013709133019) 1677721600000000000000000000000000000000000000 = N3.frac (-1331057338194453187721616796524964642955097294402807327846665946306075203) ((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) := N3.sub he114 he115 he116 he117
  have he119 : ((((q11EdgeS005G019082W.lo) + (min (min (((q11EdgeS005G019082D.lo) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.lo) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo)))))) (min (((q11EdgeS005G019082D.hi) * (((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))))) (((q11EdgeS005G019082D.hi) * (((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))))))))) - ((((1100 : Rat)) * (max ((((((PI.lo) * (q11ConsumerS005G019082C001.lo))) - (q11EdgeS005G019082T.hi))) ^ (2 : Nat)) ((((((PI.hi) * (q11ConsumerS005G019082C001.hi))) - (q11EdgeS005G019082T.lo))) ^ (2 : Nat)))))) = N3.frac (-1331057338194453187721616796524964642955097294402807327846665946306075203) ((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) := by simpa only [he106, he113] using he118
  have he120 : cellLower q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C001 = N3.frac (-1331057338194453187721616796524964642955097294402807327846665946306075203) ((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) := by simpa only [cellLower, QI.mul] using he119
  have he121 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he122 : (0 : Int) < 1 := by decide +kernel
  have he123 : (0 : Int) < 128 := by decide +kernel
  have he124 : (0 : Int) * 128 ≤ (87 : Int) * 1 := by decide +kernel
  have he125 : ((0 : Rat)) ≤ (q11ConsumerS005G019082C001.lo) := by simpa only [he121, he1] using (N3.le he122 he123 he124)
  have he126 : (0 : Int) < 128 := by decide +kernel
  have he127 : (0 : Int) < 16 := by decide +kernel
  have he128 : (87 : Int) * 16 ≤ (11 : Int) * 128 := by decide +kernel
  have he129 : (q11ConsumerS005G019082C001.lo) ≤ (q11ConsumerS005G019082C001.hi) := by simpa only [he1, he2] using (N3.le he126 he127 he128)
  have he130 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he131 : (0 : Int) < 16 := by decide +kernel
  have he132 : (0 : Int) < 1 := by decide +kernel
  have he133 : (11 : Int) * 1 ≤ (1 : Int) * 16 := by decide +kernel
  have he134 : (q11ConsumerS005G019082C001.hi) ≤ ((1 : Rat)) := by simpa only [he2, he130] using (N3.le he131 he132 he133)
  have he135 : (0 : Int) < 500 := by decide +kernel
  have he136 : (0 : Int) < ((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 363191659364712548711148163380019199999999999999999999999999999999999999 rfl
  have he137 : (-3359 : Int) * ((73345971500843138710479252040386199951171875 * 2 ^ 92 : Nat) : Int) ≤ (-1331057338194453187721616796524964642955097294402807327846665946306075203 : Int) * 500 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 554432114708842857259938282531002171322451352798596336076667026846962398500 rfl
  have he138 : (q11ConsumerS005G019082C001.lower) ≤ (cellLower q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C001) := by simpa only [he3, he120] using (N3.le he135 he136 he137)
  exact q11DecideTrue082 ⟨he125, he129, he134, he138⟩
theorem q11ConsumerS005G019082C001_left : (if q11ConsumerS005G019082C001.lo = 0 then decide (q11ConsumerS005G019082C001.lower ≤ q11EdgeEndpoint0082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G019082C001.lo = N3.frac (87) 128 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G019082C001.hi = N3.frac (11) 16 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G019082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 1 := by decide +kernel
  have he6 : (0 : Int) < 128 := by decide +kernel
  have he7 : (0 : Int) * 128 < (87 : Int) * 1 := by decide +kernel
  have he8 : ((0 : Rat)) < (q11ConsumerS005G019082C001.lo) := by simpa only [he4, he1] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_gt he8)
theorem q11ConsumerS005G019082C001_right : (if q11ConsumerS005G019082C001.hi = 1 then decide (q11ConsumerS005G019082C001.lower ≤ q11EdgeEndpointPi082W.lo) else true) = true := by
  have he1 : q11ConsumerS005G019082C001.lo = N3.frac (87) 128 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11ConsumerS005G019082C001.hi = N3.frac (11) 16 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : q11ConsumerS005G019082C001.lower = N3.frac (-3359) 500 := by simp only [q11ConsumerS005G019082C001, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he4 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he5 : (0 : Int) < 16 := by decide +kernel
  have he6 : (0 : Int) < 1 := by decide +kernel
  have he7 : (11 : Int) * 1 < (1 : Int) * 16 := by decide +kernel
  have he8 : (q11ConsumerS005G019082C001.hi) < ((1 : Rat)) := by simpa only [he2, he4] using (N3.lt he5 he6 he7)
  exact q11DecideBranchFalse082 (ne_of_lt he8)
theorem q11ConsumerS005G019082C001_ok : q11CheckCellFrom (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082C001 = true := by
  exact q11CheckCellFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11EdgeEndpoint0082W q11EdgeEndpointPi082W q11ConsumerS005G019082C001 q11EdgeEndpoint0082W_exact q11EdgeEndpointPi082W_exact q11ConsumerS005G019082C001_main q11ConsumerS005G019082C001_left q11ConsumerS005G019082C001_right
theorem q11ConsumerS005G019082_positive : decide (0 < q11LiteralS005G019082T) = true := by
  have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he2 : q11LiteralS005G019082T = N3.frac (227110011) 125000000 := by simp only [q11LiteralS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div, zero_div, div_one]
  have he3 : (0 : Int) < 1 := by decide +kernel
  have he4 : (0 : Int) < 125000000 := by decide +kernel
  have he5 : (0 : Int) * 125000000 < (227110011 : Int) * 1 := by decide +kernel
  have he6 : ((0 : Rat)) < (q11LiteralS005G019082T) := by simpa only [he1, he2] using (N3.lt he3 he4 he5)
  exact q11DecideTrue082 he6
theorem q11ConsumerS005G019082_ok : q11CheckGrpFrom (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G019082 = true := by
  apply q11CheckGrpFromLiteral082_exact (fun k => q11BTab.getD k (pt 0)) q11ConsumerS005G019082 q11LiteralS005G019082T q11LiteralS005G019082C q11LiteralS005G019082S [q11ConsumerS005G019082C000, q11ConsumerS005G019082C001] q11EdgeS005G019082W q11EdgeS005G019082D q11EdgeS005G019082T q11ConsumerS005G019082_t q11ConsumerS005G019082_cells q11LiteralS005G019082C_exact q11LiteralS005G019082S_exact q11EdgeS005G019082WDI_exact q11EdgeS005G019082T_exact q11ConsumerS005G019082_positive
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G019082C000_ok
  apply q11AllCellsFromCons082_exact
  · exact q11ConsumerS005G019082C001_ok
  exact q11AllCellsFromNil082_exact _ _ _ _

end Li2Lean.P0.Q11Data
end
