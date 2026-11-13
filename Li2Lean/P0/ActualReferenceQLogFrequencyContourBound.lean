module
public import Li2Lean.P0.ActualReferenceQLogOutsideCertificate
public import Li2Lean.P0.ActualReferenceQLogOutsideBridge

@[expose] public section


open MeasureTheory
namespace Li2Lean.P0.ActualReferenceQLogOutsideCheck
open ConfigSegment ConfigContourReference ActualReferenceQLogOutsideBridge

/-- A certified lower bound for the literal contour-frequency mixed energy. -/
theorem frequencyContour_lower :
    (350421/1000000 : ℝ) ≤
      ∫ t, contourReferencePotential (-(t : ℂ)) ∂frequencyReferenceMeasure := by
  rw [integral_contourReferencePotential_neg_frequency_eq_checker]
  have h := frequencyContourEndpoint_lower
  unfold frequencyContourEndpoint densityQ edgeQ at h
  unfold referenceDensity referenceCellRight referenceCellLeft
  norm_num only [ConfigData.referenceDenominator, Nat.cast_add, Nat.cast_one] at *
  push_cast at h
  exact h

end Li2Lean.P0.ActualReferenceQLogOutsideCheck
#print axioms Li2Lean.P0.ActualReferenceQLogOutsideCheck.frequencyContour_lower

end
