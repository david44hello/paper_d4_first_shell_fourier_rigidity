-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Curvature

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

namespace Slice
def normOne (x : FacetSpace) := ∑ i, |x i|
def signs (s : FacetSigns) : Fin 3 → ℝ := ![signValue s.1, signValue s.2.1, signValue s.2.2]
def simplex (s : FacetSigns) (r : ℝ) : Set FacetSpace :=
  {w | (∀ i, 0 ≤ signs s i * w i) ∧ normOne w ≤ r}
def offset (a l : ℝ) (b : FacetSpace) (s : FacetSigns) := min l (a-l+signDot s b)
def model (a l : ℝ) (b : FacetSpace) : Set FacetSpace :=
  ⋃ s : FacetSigns, simplex s (1/2 + offset a l b s)
def sectionSet (a l : ℝ) (b : FacetSpace) : Set FacetSpace :=
  {w | normOne w ≤ 1/2+l ∧ normOne (w-b) ≤ 1/2+a-l ∧
    (∀ i, |w i| ≤ 1/2) ∧ (∀ i, |(w-b) i| ≤ 1/2)}
def strip (r : ℝ) : Set FacetSpace :=
  {w | (∃ i, |w i| ≤ 8*r) ∧ |normOne w - 1/2| ≤ 8*r}
def point (a : ℝ) (b : FacetSpace) : X := WithLp.toLp 2 (Fin.cons (1-a) b.ofLp)

def SectionEstimate (A B C : ℝ) : Prop :=
  ∀ (a l : ℝ) (b : FacetSpace), 0 ≤ l → l ≤ a → a + ‖b‖ ≤ 1/100 →
    |volume.real (sectionSet a l b) - (A + B * ∑ s : FacetSigns, offset a l b s)| ≤
      C * (a + ‖b‖)^2

def Expansion (A B C : ℝ) : Prop :=
  ∀ (a : ℝ) (b : FacetSpace), |a| + ‖b‖ ≤ 1/100 →
    |h (point a b) - (A * max a 0 + B * F a b)| ≤ C * (|a| + ‖b‖)^3

end Slice
end Cell
