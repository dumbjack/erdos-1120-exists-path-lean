module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

open Polynomial

namespace Erdos1120

private lemma norm_sub_le_norm_one_sub_conj_mul {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z - a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have hsq : ‖z - a‖ ^ 2 ≤ ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    have hdiff : ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    linarith [mul_nonneg h1 h2]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - starRingEnd ℂ a * z)]

private noncomputable def reflectedPoly (f : ℂ[X]) : ℂ[X] :=
  (f.roots.map fun a => 1 - C (starRingEnd ℂ a) * X).prod

private lemma reflectedPoly_eval (f : ℂ[X]) (z : ℂ) :
    (reflectedPoly f).eval z = (f.roots.map fun a => 1 - starRingEnd ℂ a * z).prod := by
  unfold reflectedPoly
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  ext a
  simp [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

private lemma reflectedPoly_eval_zero (f : ℂ[X]) : (reflectedPoly f).eval 0 = 1 := by
  rw [reflectedPoly_eval]
  have hmap : (f.roots.map fun a => (1 : ℂ) - starRingEnd ℂ a * 0) =
      Multiset.replicate f.roots.card (1 : ℂ) := by
    simp
  rw [hmap, Multiset.prod_replicate, one_pow]

private lemma norm_eval_le_reflectedPoly {f : ℂ[X]} (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f.eval z‖ ≤ ‖(reflectedPoly f).eval z‖ := by
  have hfne : f ≠ 0 := hf.ne_zero
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hprod : f = (f.roots.map fun a => X - C a).prod := by
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf
      (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
    exact this.symm
  have heval : f.eval z = (f.roots.map fun a => z - a).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    ext a
    simp
  rw [heval, reflectedPoly_eval]
  have hle : ∀ a ∈ f.roots, ‖z - a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    intro a ha
    have ha' : a ∈ f.rootSet ℂ := by
      rw [Polynomial.mem_rootSet_of_ne hfne]
      exact (Polynomial.mem_roots hfne).mp ha
    have hna : ‖a‖ ≤ 1 := by
      have := hroots ha'
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact norm_sub_le_norm_one_sub_conj_mul hna hz
  have hstep : ∀ (s : Multiset ℂ), (∀ a ∈ s, ‖z - a‖ ≤ ‖1 - starRingEnd ℂ a * z‖) →
      ‖(s.map fun a => z - a).prod‖ ≤ ‖(s.map fun a => 1 - starRingEnd ℂ a * z).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
        (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) (norm_nonneg _)
  exact hstep f.roots hle

private lemma reflectedPoly_ne_zero_of_norm_lt_one {f : ℂ[X]} (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (reflectedPoly f).eval z ≠ 0 := by
  rw [reflectedPoly_eval]
  intro h0
  rw [Multiset.prod_eq_zero_iff] at h0
  rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
  have ha' : a ∈ f.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hf.ne_zero]
    exact (Polynomial.mem_roots hf.ne_zero).mp ha
  have hna : ‖a‖ ≤ 1 := by
    have := hroots ha'
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hmul : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hna (norm_nonneg z)
      _ < 1 := by linarith
  have heq : starRingEnd ℂ a * z = 1 := by linear_combination -ha0
  rw [heq, norm_one] at hmul
  exact lt_irrefl 1 hmul

private lemma exists_segment_into_sublevel {g : ℂ[X]} (hg0 : g.eval 0 = 1) (hgne : g ≠ 1) :
    ∃ z₁ : ℂ, ‖z₁‖ < 1 ∧ ‖g.eval z₁‖ < 1 ∧
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ‖(t : ℂ) * z₁‖ ≤ 1 ∧ ‖g.eval ((t : ℂ) * z₁)‖ ≤ 1 := by
  have hp_ne : g - 1 ≠ 0 := sub_ne_zero.mpr hgne
  set k : ℕ := (g - 1).rootMultiplicity 0 with hk_def
  have hk_pos : 1 ≤ k := by
    have hroot : (g - 1).IsRoot 0 := by simp [Polynomial.IsRoot, hg0]
    exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hp_ne).mpr hroot)
  have hdvd : (X - C (0 : ℂ)) ^ k ∣ g - 1 := Polynomial.pow_rootMultiplicity_dvd (g - 1) 0
  simp only [map_zero, sub_zero] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q.eval 0 ≠ 0 := by
    intro h0
    have hdvd_q : X ∣ q := by
      rw [← sub_zero X, ← map_zero C, Polynomial.dvd_iff_isRoot]
      exact h0
    rcases hdvd_q with ⟨q', hq'⟩
    have hdvd_succ : (X - C (0 : ℂ)) ^ (k + 1) ∣ g - 1 := by
      refine ⟨q', ?_⟩
      simp only [map_zero, sub_zero]
      rw [hq, hq']
      ring
    have := (Polynomial.le_rootMultiplicity_iff hp_ne).mpr hdvd_succ
    omega
  set c : ℂ := q.eval 0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hq0
  -- Choose a unit complex number u such that u ^ k * c = -‖c‖
  set θ : ℝ := (Real.pi - Complex.arg c) / (k : ℝ)
  set u : ℂ := Complex.exp (θ * Complex.I)
  have hu_norm : ‖u‖ = 1 := by
    simp [u]
  have huk_c : u ^ k * c = -((‖c‖ : ℝ) : ℂ) := by
    have h1 : u ^ k = Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [θ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast]
      field_simp [hk_ne]
    have h2 : c = (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I c).symm
    calc u ^ k * c
        = Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) *
          ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := congrArg₂ (· * ·) h1 h2
      _ = (‖c‖ : ℂ) * (Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg c : ℂ) * Complex.I)) := by ring
      _ = (‖c‖ : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = -((‖c‖ : ℝ) : ℂ) := by rw [Complex.exp_pi_mul_I]; ring
  -- Continuity of q at 0
  have hcont : ContinuousAt (fun z : ℂ => q.eval z) 0 := q.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (‖c‖ / 2) (by linarith)
  -- Pick r₀ > 0 small enough
  set r₀ : ℝ := min (1 / 2) (min (δ / 2) (min 1 (1 / (2 * ‖c‖ + 1))))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by norm_num) (lt_min (by linarith) (lt_min (by norm_num) ?_))
    positivity
  have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr₀_lt_δ : r₀ < δ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hr₀_le_c : r₀ ≤ 1 / (2 * ‖c‖ + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr₀_c_le : r₀ ^ k * ‖c‖ ≤ 1 / 2 := by
    have hr₀_pow : r₀ ^ k ≤ r₀ := by
      have hle1 : r₀ ≤ 1 := le_of_lt hr₀_lt_one
      calc r₀ ^ k ≤ r₀ ^ 1 := pow_le_pow_of_le_one (le_of_lt hr₀_pos) hle1 hk_pos
        _ = r₀ := pow_one r₀
    have hmul : r₀ * ‖c‖ ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 2 * ‖c‖ + 1 := by linarith
      have h1 : r₀ * (2 * ‖c‖ + 1) ≤ 1 := (le_div_iff₀ hpos).mp hr₀_le_c
      nlinarith
    nlinarith
  have hbound : ∀ r : ℝ, 0 < r → r ≤ r₀ → ‖g.eval ((r : ℂ) * u)‖ < 1 := by
    intro r hr_pos hr_le
    have hru_dist : dist ((r : ℂ) * u) 0 < δ := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
        hu_norm, mul_one]
      exact lt_of_le_of_lt hr_le hr₀_lt_δ
    have hq_diff : ‖q.eval ((r : ℂ) * u) - c‖ < ‖c‖ / 2 := by
      simpa [dist_eq_norm, c] using hδ hru_dist
    have hgeval : g.eval ((r : ℂ) * u) =
        ((1 - r ^ k * ‖c‖ : ℝ) : ℂ) + ((r : ℂ) ^ k * u ^ k) * (q.eval ((r : ℂ) * u) - c) := by
      have h1 : (g - 1).eval ((r : ℂ) * u) = ((r : ℂ) * u) ^ k * q.eval ((r : ℂ) * u) := by
        rw [hq]
        simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      simp only [Polynomial.eval_sub, Polynomial.eval_one] at h1
      have h2 : g.eval ((r : ℂ) * u) = 1 + (r : ℂ) ^ k * (u ^ k * q.eval ((r : ℂ) * u)) := by
        linear_combination h1 + (by ring : ((r : ℂ) * u) ^ k * q.eval ((r : ℂ) * u) -
          (r : ℂ) ^ k * (u ^ k * q.eval ((r : ℂ) * u)) = 0)
      rw [h2]
      push_cast
      have h3 : u ^ k * q.eval ((r : ℂ) * u) = -((‖c‖ : ℝ) : ℂ) + u ^ k * (q.eval ((r : ℂ) * u) - c) := by
        linear_combination huk_c
      rw [h3]
      ring
    rw [hgeval]
    have hrk_c_le : r ^ k * ‖c‖ ≤ 1 / 2 := by
      have : r ^ k ≤ r₀ ^ k := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le k
      nlinarith
    have hnorm1 : ‖((1 - r ^ k * ‖c‖ : ℝ) : ℂ)‖ = 1 - r ^ k * ‖c‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hnorm2 : ‖((r : ℂ) ^ k * u ^ k) * (q.eval ((r : ℂ) * u) - c)‖ < r ^ k * (‖c‖ / 2) := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr_pos), hu_norm, one_pow, mul_one]
      exact mul_lt_mul_of_pos_left hq_diff (pow_pos hr_pos k)
    have htri := norm_add_le ((1 - r ^ k * ‖c‖ : ℝ) : ℂ)
      (((r : ℂ) ^ k * u ^ k) * (q.eval ((r : ℂ) * u) - c))
    have hrk_pos : 0 < r ^ k * ‖c‖ := mul_pos (pow_pos hr_pos k) hc_pos
    linarith
  refine ⟨(r₀ : ℂ) * u, ?_, hbound r₀ hr₀_pos le_rfl, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₀_pos), hu_norm, mul_one]
    exact hr₀_lt_one
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    constructor
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₀_pos), hu_norm, mul_one]
      nlinarith
    · by_cases htz : t = 0
      · subst htz
        simp [hg0]
      · have htr_pos : 0 < t * r₀ := mul_pos (lt_of_le_of_ne ht0 (Ne.symm htz)) hr₀_pos
        have htr_le : t * r₀ ≤ r₀ := by nlinarith
        have heq : (t : ℂ) * ((r₀ : ℂ) * u) = ((t * r₀ : ℝ) : ℂ) * u := by push_cast; ring
        rw [heq]
        exact le_of_lt (hbound (t * r₀) htr_pos htr_le)

private def segPath (a b : ℂ) : Path a b where
  toFun t := (1 - (t : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Clunie and Netanyahu (personal communication, reported in [Ha74]): $E$ always contains a path
joining $0$ to the unit circle. -/
theorem erdos_1120.variants.exists_path (f : ℂ[X]) (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ γ : Path (0 : ℂ) w, Set.range γ ⊆ {z | ‖f.eval z‖ ≤ 1} := by
  set g : ℂ[X] := reflectedPoly f
  have hg0 : g.eval 0 = 1 := reflectedPoly_eval_zero f
  by_cases hg1 : g = 1
  · refine ⟨1, norm_one, segPath 0 1, ?_⟩
    rintro z ⟨t, rfl⟩
    have hz : ‖segPath 0 1 t‖ ≤ 1 := by
      simp only [segPath, Path.coe_mk_mk, mul_zero, zero_add, mul_one, Complex.norm_real,
        Real.norm_of_nonneg t.2.1]
      exact t.2.2
    have hle := norm_eval_le_reflectedPoly hf hroots hz
    simp only [Set.mem_ofPred_eq]
    simpa [g, hg1] using hle
  · obtain ⟨z₁, hz₁_norm, hz₁_g, hseg₁⟩ := exists_segment_into_sublevel hg0 hg1
    let U : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ ‖g.eval z‖ < 1}
    have hU_open : IsOpen U := by
      exact (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (g.continuous.norm) continuous_const)
    have hz₁_U : z₁ ∈ U := ⟨hz₁_norm, hz₁_g⟩
    let C : Set ℂ := connectedComponentIn U z₁
    have hC_sub_U : C ⊆ U := connectedComponentIn_subset U z₁
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have hC_conn : IsConnected C :=
      ⟨⟨z₁, mem_connectedComponentIn hz₁_U⟩, isPreconnected_connectedComponentIn⟩
    have hC_path : IsPathConnected C := hC_open.isConnected_iff_isPathConnected.mp hC_conn
    have hC_bdd : Bornology.IsBounded C := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      intro z hz
      simpa [Metric.mem_ball, dist_zero_right] using (hC_sub_U hz).1
    -- Claim: there exists w ∈ closure C with ‖w‖ = 1 and ‖g.eval w‖ < 1
    have hex_w : ∃ w ∈ closure C, ‖w‖ = 1 ∧ ‖g.eval w‖ < 1 := by
      by_contra hno
      push Not at hno
      have hfront_ge : ∀ w ∈ frontier C, 1 ≤ ‖g.eval w‖ := by
        intro w hw
        have hw_cl : w ∈ closure C := hw.1
        have hw_not_C : w ∉ C := by
          have h2 := hw.2
          rwa [hC_open.interior_eq] at h2
        have hw_le : ‖w‖ ≤ 1 := by
          have hsub : closure C ⊆ Metric.closedBall (0 : ℂ) 1 := by
            refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
            simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt (hC_sub_U hz).1
          simpa [Metric.mem_closedBall, dist_zero_right] using hsub hw_cl
        rcases eq_or_lt_of_le hw_le with hw_eq | hw_lt
        · exact hno w hw_cl hw_eq
        · by_contra hlt
          push Not at hlt
          have hw_U : w ∈ U := ⟨hw_lt, hlt⟩
          obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open w hw_U
          obtain ⟨y, hy_C, hy_ball⟩ := Metric.mem_closure_iff.mp hw_cl ε hε_pos
          have hy_ball' : y ∈ Metric.ball w ε := by
            simpa [Metric.mem_ball, dist_comm] using hy_ball
          have hball_conn : IsPreconnected (Metric.ball w ε) :=
            (convex_ball w ε).isPreconnected
          have hball_sub_C : Metric.ball w ε ⊆ C := by
            have hy_eq : connectedComponentIn U y = C :=
              (connectedComponentIn_eq hy_C).symm
            rw [← hy_eq]
            exact hball_conn.subset_connectedComponentIn hy_ball' hball
          exact hw_not_C (hball_sub_C (Metric.mem_ball_self hε_pos))
      have hcl_ne : ∀ z ∈ closure C, g.eval z ≠ 0 := by
        intro z hz
        by_cases hzC : z ∈ C
        · exact reflectedPoly_ne_zero_of_norm_lt_one hf hroots (hC_sub_U hzC).1
        · have hzF : z ∈ frontier C := ⟨hz, by rwa [hC_open.interior_eq]⟩
          have hge := hfront_ge z hzF
          intro h0
          rw [h0, norm_zero] at hge
          linarith
      let h : ℂ → ℂ := fun z => (g.eval z)⁻¹
      have hh_diff : DiffContOnCl ℂ h C := by
        refine ⟨?_, ?_⟩
        · intro z hz
          exact (g.differentiableAt.inv (hcl_ne z (subset_closure hz))).differentiableWithinAt
        · intro z hz
          exact (g.continuous.continuousAt.inv₀ (hcl_ne z hz)).continuousWithinAt
      have hh_front : ∀ w ∈ frontier C, ‖h w‖ ≤ 1 := by
        intro w hw
        have hge := hfront_ge w hw
        simp only [h, norm_inv]
        exact inv_le_one_of_one_le₀ hge
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hC_bdd hh_diff hh_front
        (subset_closure (mem_connectedComponentIn hz₁_U))
      simp only [h, norm_inv] at hmax
      have hg_pos : 0 < ‖g.eval z₁‖ := norm_pos_iff.mpr (hcl_ne z₁ (subset_closure (mem_connectedComponentIn hz₁_U)))
      have : 1 ≤ ‖g.eval z₁‖ := (inv_le_one_iff₀.mp hmax).resolve_left (not_le.mpr hg_pos)
      linarith
    obtain ⟨w, hw_cl, hw_norm, hw_g⟩ := hex_w
    have hg_open : IsOpen {z : ℂ | ‖g.eval z‖ < 1} := isOpen_lt g.continuous.norm continuous_const
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hg_open w hw_g
    obtain ⟨z₂, hz₂_C, hz₂_dist⟩ := Metric.mem_closure_iff.mp hw_cl δ hδ_pos
    have hz₂_ball : z₂ ∈ Metric.ball w δ := by
      simpa [Metric.mem_ball, dist_comm] using hz₂_dist
    have hjoin : JoinedIn C z₁ z₂ := hC_path.joinedIn z₁ (mem_connectedComponentIn hz₁_U) z₂ hz₂_C
    obtain ⟨γ₂, hγ₂⟩ := hjoin
    let γ₁ : Path (0 : ℂ) z₁ := segPath 0 z₁
    let γ₃ : Path z₂ w := segPath z₂ w
    refine ⟨w, hw_norm, (γ₁.trans γ₂).trans γ₃, ?_⟩
    rintro z ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hmem : ((γ₁.trans γ₂).trans γ₃) t ∈ Set.range γ₁ ∪ Set.range γ₂ ∪ Set.range γ₃ := by
      have h1 : ((γ₁.trans γ₂).trans γ₃) t ∈ Set.range (γ₁.trans γ₂) ∪ Set.range γ₃ := by
        rw [← Path.trans_range]
        exact Set.mem_range_self t
      rcases h1 with h12 | h3
      · rw [Path.trans_range] at h12
        rcases h12 with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    rcases hmem with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]
      have heq : γ₁ s = ((s : ℝ) : ℂ) * z₁ := by simp [γ₁, segPath]
      rw [heq]
      have ⟨hzn, hzg⟩ := hseg₁ s s.2
      exact le_trans (norm_eval_le_reflectedPoly hf hroots hzn) hzg
    · rw [← hs]
      have hzC : γ₂ s ∈ C := hγ₂ s
      have ⟨hzn, hzg⟩ := hC_sub_U hzC
      exact le_trans (norm_eval_le_reflectedPoly hf hroots (le_of_lt hzn)) (le_of_lt hzg)
    · rw [← hs]
      have hz_in_ball : γ₃ s ∈ Metric.ball w δ := by
        have hconv := convex_ball w δ
        have h1 : z₂ ∈ Metric.ball w δ := hz₂_ball
        have h2 : w ∈ Metric.ball w δ := Metric.mem_ball_self hδ_pos
        have := hconv h1 h2 (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
        simpa [γ₃, segPath, smul_eq_mul, Complex.real_smul] using this
      have hz_in_disk : γ₃ s ∈ Metric.closedBall (0 : ℂ) 1 := by
        have hconv := convex_closedBall (0 : ℂ) 1
        have h1 : z₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt (hC_sub_U hz₂_C).1
        have h2 : w ∈ Metric.closedBall (0 : ℂ) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using le_of_eq hw_norm
        have := hconv h1 h2 (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
        simpa [γ₃, segPath, smul_eq_mul, Complex.real_smul] using this
      have hzn : ‖γ₃ s‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_in_disk
      have hzg : ‖g.eval (γ₃ s)‖ < 1 := hδ_ball hz_in_ball
      exact le_trans (norm_eval_le_reflectedPoly hf hroots hzn) (le_of_lt hzg)

end Erdos1120
