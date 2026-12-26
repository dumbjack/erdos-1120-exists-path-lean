module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

open Polynomial

namespace Erdos1120

/-- Clunie and Netanyahu (personal communication, reported in [Ha74]): $E$ always contains a path
joining $0$ to the unit circle. -/
theorem erdos_1120.variants.exists_path (f : ℂ[X]) (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ γ : Path (0 : ℂ) w, Set.range γ ⊆ {z | ‖f.eval z‖ ≤ 1} := by
  sorry

end Erdos1120
