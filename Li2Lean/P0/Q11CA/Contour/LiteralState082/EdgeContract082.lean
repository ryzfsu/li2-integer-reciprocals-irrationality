/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.Q11GammaContourCertificate

@[expose] public section
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor

/- SOURCE ONLY, uncompiled. Provenance: original in-project contour evaluator.
   These bridges rewrite exact receipts; they do not evaluate a prefix. -/
def q11QIFields082 (a b : QI) : Prop := a.lo = b.lo ∧ a.hi = b.hi

theorem q11QIFields082_sound {a b : QI} (h : q11QIFields082 a b) : a = b := by
  cases a
  cases b
  simp_all [q11QIFields082]

def q11EVFields082 (a b : EV) : Prop :=
  q11QIFields082 a.g b.g ∧ q11QIFields082 a.l b.l ∧ q11QIFields082 a.a b.a

theorem q11EVFields082_sound {a b : EV} (h : q11EVFields082 a b) : a = b := by
  have hg := q11QIFields082_sound h.1
  have hl := q11QIFields082_sound h.2.1
  have ha := q11QIFields082_sound h.2.2
  cases a
  cases b
  simp_all

/- hsum descends in its last argument while its starting index increases.
   For n=6 generate k=6,n=0 first, then k=5,n=1 through k=0,n=6. -/
theorem q11HornerZero082_exact (z : Rat) (k : Nat) : hsum z k 0 = 0 := rfl

theorem q11HornerNext082_exact (z : Rat) (k n : Nat) (previous next : Rat)
    (hprevious : hsum z (k + 1) n = previous)
    (hstep : 1 / ((2 * k + 1 : Nat) : Rat) + z * previous = next) :
    hsum z k (n + 1) = next := by
  change 1 / ((2 * k + 1 : Nat) : Rat) + z * hsum z (k + 1) n = next
  rw [hprevious]
  exact hstep

theorem q11PowerZero082_exact (z : Rat) : z ^ (0 : Nat) = 1 := pow_zero z

theorem q11PowerNext082_exact (z : Rat) (n : Nat) (previous next : Rat)
    (hprevious : z ^ n = previous) (hstep : previous * z = next) :
    z ^ (n + 1) = next := by
  rw [pow_succ, hprevious]
  exact hstep

/- The real logPos branch, with the original rdn/rup, six-term Horner
   expression, remainder and final outward rnd preserved exactly. -/
def q11LogPosFinish082 (q : Rat) (k : Int) (down up y horner power : Rat) : QI :=
  if down ≤ 0 then ⟨1 - 1 / q, q - 1⟩ else
    let poly := 2 * (y * horner)
    let rem := 2 * (|y| * power / (1 - y ^ 2))
    rnd (add ⟨poly - rem, poly + rem + (up - down) / down⟩ (smul k L2))

theorem q11LogPos082_exact (q : Rat) (k : Int) (down up y horner power : Rat) (P : QI)
    (hd : rdn (q / pow2z k) = down) (hu : rup (q / pow2z k) = up)
    (hy : logCoordinate down = y)
    (hh : hsum (y ^ 2) 0 nLog = horner) (hp : (y ^ 2) ^ nLog = power)
    (hfinish : q11QIFields082 (q11LogPosFinish082 q k down up y horner power) P) :
    logPos q k = P := by
  unfold logPos
  rw [hd, hu]
  simp only [lpolyF, lremF, hy, hh, hp]
  exact q11QIFields082_sound hfinish

theorem q11LogI082_exact (q : Rat) (k : Int) (P L : QI)
    (hk : logRed q = k) (hpos : logPos q k = P)
    (hfinish : q11QIFields082 (if q ≤ 0 then pt 0 else P) L) : logI q = L := by
  unfold logI
  rw [hk, hpos]
  exact q11QIFields082_sound hfinish

/- atanS's actual reduced argument and atser Horner/remainder, unchanged. -/
def q11AtserFinish082 (down up horner power : Rat) : QI :=
  let poly := down * horner
  let rem := |down| * power / (2 * nAtan + 1)
  ⟨poly - rem, poly + rem + (up - down)⟩

theorem q11Atser082_exact (r down up horner power : Rat) (S : QI)
    (hd : rdn r = down) (hu : rup r = up)
    (hh : hsum (-down ^ 2) 0 nAtan = horner) (hp : (down ^ 2) ^ nAtan = power)
    (hfinish : q11QIFields082 (q11AtserFinish082 down up horner power) S) : atser r = S := by
  unfold atser sprF sremF
  rw [hd, hu, hh, hp]
  exact q11QIFields082_sound hfinish

theorem q11AtanS082_exact (w r : Rat) (k : Nat) (S A : QI)
    (hk : atIdx w = k) (hr : (w - (k : Rat) / 4) / (1 + w * ((k : Rat) / 4)) = r)
    (hs : atser r = S) (hfinish : q11QIFields082 (add (atTab k) S) A) : atanS w = A := by
  dsimp only [atanS]
  rw [hk, hr, hs]
  exact q11QIFields082_sound hfinish

def q11AtanPArg082 (w : Rat) : Rat := if 1 < w then 1 / w else w

def q11AtanPFinish082 (w : Rat) (S : QI) : QI :=
  if 1 < w then sub (smul (1 / 2) PI) S else S

theorem q11AtanP082_exact (w v : Rat) (S P : QI)
    (hv : q11AtanPArg082 w = v) (hs : atanS v = S)
    (hfinish : q11QIFields082 (q11AtanPFinish082 w S) P) : atanP w = P := by
  have hbase : atanP w = q11AtanPFinish082 w (atanS (q11AtanPArg082 w)) := by
    unfold atanP q11AtanPFinish082 q11AtanPArg082
    split_ifs <;> rfl
  rw [hbase, hv, hs]
  exact q11QIFields082_sound hfinish

def q11AtanMagnitude082 (w : Rat) : Rat := if w < 0 then -w else w

theorem q11AtanI082_exact (w v : Rat) (P A : QI)
    (hv : q11AtanMagnitude082 w = v) (hp : atanP v = P)
    (hfinish : q11QIFields082 (rnd (if w < 0 then neg P else P)) A) : atanI w = A := by
  have hbase : atanI w = rnd (if w < 0 then neg (atanP (q11AtanMagnitude082 w))
      else atanP (q11AtanMagnitude082 w)) := by
    unfold atanI q11AtanMagnitude082
    split_ifs <;> rfl
  rw [hbase, hv, hp]
  exact q11QIFields082_sound hfinish

theorem q11Edge082_exact (u Y q w : Rat) (L A : QI) (e : EV)
    (hq : u ^ 2 + Y ^ 2 = q) (hw : u / Y = w)
    (hl : logI q = L) (ha : atanI w = A)
    (hfinish : q11EVFields082 (edgeOf u Y (smul (1 / 2) L) A) e) : edge u Y = e := by
  unfold edge
  rw [hq, hw, hl, ha]
  exact q11EVFields082_sound hfinish

theorem q11TFromAtan082_exact (t : Rat) (A T : QI)
    (ha : atanI t = A) (ht : q11QIFields082 (smul 2 A) T) : smul 2 (atanI t) = T := by
  rw [ha]
  exact q11QIFields082_sound ht

/- Global constants are authenticated once. The final small core decisions
   use their literal values; no log evaluator is hidden in a core alias. -/
def q11WICoreLiteral082 (X : Rat) (pe fe : List EV) (e0 e2 : EV) (F : FS)
    (L11lit L2lit MLClit : QI) : QI :=
  sub (q11SegCombI (fun j => (pe.getD j dflt).g) (fun j => (fe.getD j dflt).g) e0.g e2.g
    (smul X L11lit) (add (pt (1 / 2)) (smul (1 / 2) L2lit)))
    (smul 2 (sub MLClit F.v))

def q11DICoreLiteral082 (Xp Yp : Rat) (pe fe : List EV) (e0 e2 : EV) (F : FS)
    (L11lit : QI) : QI :=
  let ds : EV → QI := fun e => add (smul Xp e.l) (smul Yp e.a)
  sub (q11SegCombI (fun j => ds (pe.getD j dflt)) (fun j => ds (fe.getD j dflt))
    (ds e0) (ds e2) (smul Xp L11lit) (pt 0)) (smul 2 F.d)

theorem q11WICore082_exact (X : Rat) (pe fe : List EV) (e0 e2 : EV) (F : FS)
    (L11lit L2lit MLClit W : QI)
    (h11 : L11 = L11lit) (h2 : L2 = L2lit) (hm : q11MLC = MLClit)
    (hfinish : q11QIFields082 (q11WICoreLiteral082 X pe fe e0 e2 F L11lit L2lit MLClit) W) :
    q11WIcore X pe fe e0 e2 F = W := by
  unfold q11WIcore
  rw [h11, h2, hm]
  exact q11QIFields082_sound hfinish

theorem q11DICore082_exact (Xp Yp : Rat) (pe fe : List EV) (e0 e2 : EV) (F : FS)
    (L11lit D : QI) (h11 : L11 = L11lit)
    (hfinish : q11QIFields082 (q11DICoreLiteral082 Xp Yp pe fe e0 e2 F L11lit) D) :
    q11DIcore Xp Yp pe fe e0 e2 F = D := by
  unfold q11DIcore
  rw [h11]
  exact q11QIFields082_sound hfinish

theorem q11WDIFromReceipts082_exact (b : Nat → QI) (c s X Y Xp Yp : Rat)
    (pe fe : List EV) (e0 e2 : EV) (F : FS) (W D : QI)
    (hX : ellXq c = X) (hY : ellYq s = Y)
    (hXp : -(12783 / 10000 : Rat) * s = Xp) (hYp : (229 / 200 : Rat) * c = Yp)
    (hpe : q11PEdges X Y = pe) (hfe : q11FEdges X Y = fe)
    (h0 : edge X Y = e0) (h2 : edge (X - 2) Y = e2)
    (hF : q11FstateFrom b c s 48 = F)
    (hW : q11WIcore X pe fe e0 e2 F = W)
    (hD : q11DIcore Xp Yp pe fe e0 e2 F = D) : q11WDIFrom b c s = (W, D) := by
  dsimp only [q11WDIFrom]
  rw [hX, hY, hXp, hYp, hpe, hfe, h0, h2, hF, hW, hD]

theorem q11WIFromReceipts082_exact (b : Nat → QI) (c s X Y : Rat)
    (pe fe : List EV) (e0 e2 : EV) (F : FS) (W : QI)
    (hX : ellXq c = X) (hY : ellYq s = Y)
    (hpe : q11PEdges X Y = pe) (hfe : q11FEdges X Y = fe)
    (h0 : edge X Y = e0) (h2 : edge (X - 2) Y = e2)
    (hF : q11FstateFrom b c s 48 = F)
    (hW : q11WIcore X pe fe e0 e2 F = W) : q11WIFrom b c s = W := by
  unfold q11WIFrom
  rw [hX, hY, hpe, hfe, h0, h2, hF, hW]

end Li2Lean.P0.Q11Data
end
