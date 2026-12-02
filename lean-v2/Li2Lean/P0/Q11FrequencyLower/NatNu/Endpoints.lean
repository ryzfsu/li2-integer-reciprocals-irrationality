module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Defs
public import Li2Lean.P0.CA.Frequency.NatCheck.PairSound

@[expose] public section
set_option Elab.async false
namespace Li2Lean.P0.Q11Data.NatNu.Endpoints
open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.Q11Data.PrefixSpine112

def weightedTerms : NatCheck.Pages NatCheck.Term := .branch (.branch (.leaf [
  ⟨⟨1, 0⟩, 1, ⟨5, 0⟩, 4⟩,
  ⟨⟨0, 1⟩, 1, ⟨1, 0⟩, 4⟩,
  ⟨⟨1, 0⟩, 1, ⟨2, 0⟩, 1⟩,
  ⟨⟨0, 1⟩, 1, ⟨0, 0⟩, 1⟩,
  ⟨⟨0, 1⟩, 1, ⟨0, 0⟩, 1⟩,
  ⟨⟨1, 0⟩, 1, ⟨0, 1⟩, 2⟩,
  ⟨⟨0, 4669092505312⟩, 3000000000000, ⟨0, 1⟩, 2⟩,
  ⟨⟨4669092505312, 0⟩, 3000000000000, ⟨0, 3⟩, 2⟩]) (.leaf [
  ⟨⟨0, 1304157351620⟩, 3000000000000, ⟨0, 3⟩, 2⟩,
  ⟨⟨1304157351620, 0⟩, 3000000000000, ⟨0, 5⟩, 2⟩,
  ⟨⟨0, 26750143068⟩, 3000000000000, ⟨0, 5⟩, 2⟩,
  ⟨⟨26750143068, 0⟩, 3000000000000, ⟨0, 7⟩, 2⟩,
  ⟨⟨0, 0⟩, 3000000000000, ⟨0, 7⟩, 2⟩,
  ⟨⟨0, 0⟩, 3000000000000, ⟨0, 9⟩, 2⟩,
  ⟨⟨224, 0⟩, 3000000000000, ⟨8, 0⟩, 32⟩,
  ⟨⟨0, 224⟩, 3000000000000, ⟨12, 0⟩, 32⟩])) (.branch (.leaf [
  ⟨⟨0, 0⟩, 3000000000000, ⟨12, 0⟩, 32⟩,
  ⟨⟨0, 0⟩, 3000000000000, ⟨16, 0⟩, 32⟩,
  ⟨⟨861621250600, 0⟩, 3000000000000, ⟨16, 0⟩, 32⟩,
  ⟨⟨0, 861621250600⟩, 3000000000000, ⟨20, 0⟩, 32⟩,
  ⟨⟨1655513076232, 0⟩, 3000000000000, ⟨20, 0⟩, 32⟩,
  ⟨⟨0, 1655513076232⟩, 3000000000000, ⟨24, 0⟩, 32⟩,
  ⟨⟨2086833534800, 0⟩, 3000000000000, ⟨24, 0⟩, 32⟩,
  ⟨⟨0, 2086833534800⟩, 3000000000000, ⟨28, 0⟩, 32⟩]) (.leaf [
  ⟨⟨2573270448992, 0⟩, 3000000000000, ⟨28, 0⟩, 32⟩,
  ⟨⟨0, 2573270448992⟩, 3000000000000, ⟨32, 0⟩, 32⟩,
  ⟨⟨2999999999968, 0⟩, 3000000000000, ⟨32, 0⟩, 32⟩,
  ⟨⟨0, 2999999999968⟩, 3000000000000, ⟨36, 0⟩, 32⟩,
  ⟨⟨2999999999968, 0⟩, 3000000000000, ⟨36, 0⟩, 32⟩,
  ⟨⟨0, 2999999999968⟩, 3000000000000, ⟨40, 0⟩, 32⟩]))

theorem weightedTerms_eq :
    weightedTerms.flatten.map NatCheck.Term.toTermI = q11FrequencyTermsIWeighted := rfl

theorem weightedTerms_valid : ∀ term ∈ weightedTerms.flatten, term.valid :=
  NatCheck.validPages_sound weightedTerms (by decide +kernel)

def project (r : Row) : NatCheck.Row := ⟨r.ln,r.ld,r.hn,r.hd,0,0,0,0⟩

def contribution (r : Row) : Int :=
  termsLowM (Int.ofNat r.ln) r.ld (Int.ofNat r.hn) r.hd q11FrequencyTermsIWeighted

def step (packed : Nat) (row : Row) (p q : Nat) (total : NatCheck.Signed) : Bool :=
  Nat.beq row.ln p && Nat.beq row.ld q && Nat.blt 0 row.ld && Nat.blt 0 row.floorDen &&
    Nat.ble row.ld (Nat.mul 2 row.ln) && Nat.ble (Nat.mul 10 row.hn) (Nat.mul 81 row.hd) &&
    guardN row &&
    (match sumsN packed row with
     | (positive,negative) =>
       lowerCheck row (NatCheck.value total)
         (NatCheck.LogTable.ge (Nat.succ (rLoN row)) (rDenN row)).2 positive negative)

theorem step_sound (packed : Nat) (row : Row) (p q : Nat) (total : NatCheck.Signed)
    (ht : NatCheck.value total = contribution row) (hc : step packed row p q total = true) :
    chainStep packed row p q (weightedEnd p q) (weightedEnd row.hn row.hd) = true := by
  have tests := hc
  simp only [step, Bool.and_eq_true] at tests
  obtain ⟨⟨⟨⟨⟨⟨⟨hpBool,hqBool⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := tests
  have hp : row.ln = p := Nat.eq_of_beq_eq_true hpBool
  have hq : row.ld = q := Nat.eq_of_beq_eq_true hqBool
  subst p
  subst q
  unfold chainStep weightedEnd q11EndValsWeighted
  rw [termsLowV_eq]
  unfold step at hc
  rw [ht, NatCheck.LogTable.ge_eq] at hc
  cases he : sumsN packed row with
  | mk pos neg =>
    simpa only [he, contribution, lHiN] using hc

def steps (packed : Nat) : List Row → List NatCheck.Signed → Nat → Nat → Bool
  | [], [], _, _ => true
  | r :: rs, t :: ts, p, q => step packed r p q t && steps packed rs ts r.hn r.hd
  | _, _, _, _ => false

def oldSteps (packed : Nat) : List Row → Nat → Nat → Bool
  | [], _, _ => true
  | r :: rs, p, q =>
    chainStep packed r p q (weightedEnd p q) (weightedEnd r.hn r.hd) && oldSteps packed rs r.hn r.hd

theorem steps_sound (packed : Nat) (rs : List Row) (ts : List NatCheck.Signed) (p q : Nat)
    (h : steps packed rs ts p q = true) (ht : ts.map NatCheck.value = rs.map contribution) :
    oldSteps packed rs p q = true := by
  induction rs generalizing ts p q with
  | nil => rfl
  | cons r rs ih =>
    cases ts with
    | nil => simp [steps] at h
    | cons t ts =>
      simp only [steps, Bool.and_eq_true] at h
      simp only [List.map_cons, List.cons.injEq] at ht
      exact Bool.and_eq_true_iff.mpr ⟨step_sound _ _ _ _ _ ht.1 h.1, ih _ _ _ h.2 ht.2⟩

def six (packed : Nat) (a b c d e f : Row) : Bool :=
  let rows := [a,b,c,d,e,f]
  let projected := rows.map project
  projected.all (fun r => Nat.blt 0 r.q && Nat.blt 0 r.h) &&
    steps packed rows (NatCheck.fastTotals projected a.ln a.ld weightedTerms) a.ln a.ld

theorem six_sound (packed : Nat) (a b c d e f : Row) (h : six packed a b c d e f = true) :
    chainSix packed a b c d e f = true := by
  let rows := [a,b,c,d,e,f]
  change ((rows.map project).all (fun r => Nat.blt 0 r.q && Nat.blt 0 r.h) &&
    steps packed rows (NatCheck.fastTotals (rows.map project) a.ln a.ld weightedTerms) a.ln a.ld) =
    true at h
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp h
  have valid (r : NatCheck.Row) (hr : r ∈ rows.map project) : r.validEndpoints := by
    have m := List.all_eq_true.mp hv r hr
    simpa only [Bool.and_eq_true, Nat.blt_eq, NatCheck.Row.validEndpoints] using m
  have eq := NatCheck.totals_eq weightedTerms (rows.map project) a.ln a.ld weightedTerms_valid valid
  have ident (r : Row) : NatCheck.rowTerms weightedTerms.flatten (project r) = contribution r := by
    unfold NatCheck.rowTerms contribution
    rw [weightedTerms_eq]
    rfl
  have mapEq : (NatCheck.fastTotals (rows.map project) a.ln a.ld weightedTerms).map NatCheck.value =
      rows.map contribution := by
    rw [NatCheck.fastTotals_eq, eq, List.map_map]
    exact congrArg (fun fn => rows.map fn) (funext ident)
  have pass := steps_sound _ _ _ _ _ hc mapEq
  simpa only [rows, oldSteps, chainSix, Bool.and_true, Bool.and_assoc] using pass

end Li2Lean.P0.Q11Data.NatNu.Endpoints
end
