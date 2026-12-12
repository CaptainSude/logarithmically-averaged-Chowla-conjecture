import Liouville.LaunchFinish

/-!
An extraction for the companion paper on logarithmically averaged Chowla.
Run with Lean 4.24 in the disjunctivity project at
350b2149b4089c2b8699b6be7a79f28444d5ae97 using
  lake env lean /path/to/ShortOrderCore.lean
-/

namespace Liouville.FixedOrder
open NilCatalog Sliding
noncomputable section

theorem short_of_inputs
    (h : Prefix.FormulaInput) (hp : Coeff.LinearInput)
    (cs : Launch.ChartInput) (fac : Launch.FactorInput) (sv : Launch.SieveInput)
    {A : OrbitCharts} (m : MalcevModel A) {K : ℝ} (hk : 0 ≤ K) :
    ShortIntervals (A.sequences hk) := by
  have pnt := h.trivial.formula.pnt.inputs
  have gm := Launch.initial_geometry pnt cs fac sv
  have hg := (gm.reduce pnt).masked pnt hp h.trivial.formula.twists
  have ti := hg.induction.coordinateInduction.classTwoInduction.liftInduction.tower
  exact (masked_cover m hk).short (dyadic_of_formula h).twist ti

open Filter Topology Finset
open scoped Classical

abbrev Vertex (r : ℕ) := Fin r → Bool

variable (r : ℕ)

/-- The 2^r integers are the vertices of a possibly degenerate
    integer cube. The range Fin B enforces the interval restriction. -/
def cubes (B : ℕ) : Finset (Vertex r → Fin B) :=
  univ.filter fun v => ∃ (x : ℤ) (d : Fin r → ℤ),
    ∀ e : Vertex r, ((v e).val : ℤ) = x + ∑ i, if e i then d i else 0

def moment (B n : ℕ) : ℝ :=
  (∑ v ∈ cubes r B, ∏ e : Vertex r, sign (n + (v e).val)) / (cubes r B).card

def localNorm (B n : ℕ) : ℝ := |moment r B n| ^ (((2 : ℝ) ^ r)⁻¹)

theorem localNorm_bounds (B n : ℕ) : 0 ≤ localNorm r B n ∧ localNorm r B n ≤ 1 := by
  have hm : |moment r B n| ≤ 1 := by
    unfold moment
    by_cases h : (cubes r B).card = 0
    · simp [h]
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ((cubes r B).card : ℝ)),
        div_le_iff₀ (by positivity : 0 < ((cubes r B).card : ℝ)), one_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    simp [Finset.abs_prod, Residues.sign_abs]
  unfold localNorm
  exact ⟨Real.rpow_nonneg (abs_nonneg _) _,
    Real.rpow_le_one (abs_nonneg _) hm (by positivity)⟩

/-- The sole additional mathematical input to the last theorem.
    A single chart may package a finite family by taking its product.
    For r ≥ 3 this is the U^r inverse statement specialized to the Liouville sign. -/
def ChartInverseOrder : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (A : OrbitCharts) (_ : MalcevModel A) (K : ℝ) (hk : 0 ≤ K)
    (δ : ℝ) (_ : 0 < δ) (B₀ : ℕ), ∀ B ≥ B₀, ∀ n : ℕ,
      ε ≤ localNorm r B n → δ ≤ peak (A.sequences hk) B n

def ShortOrder : Prop :=
  ∀ Y B : ℕ → ℕ, Tendsto Y atTop atTop → Tendsto B atTop atTop →
    Tendsto (fun i => Real.log (B i) / Real.log (Y i)) atTop (𝓝 0) →
    Tendsto (fun i => Real.log (Real.log (Y i)) / Real.log (B i)) atTop (𝓝 0) →
    Tendsto (fun i => (∑ x ∈ Ico (Y i) (Y i + Y i), localNorm r (B i) (x+1)) / (Y i : ℝ))
      atTop (𝓝 0)

theorem mean_of_inverse
    (hc : ∀ {A : OrbitCharts}, MalcevModel A → ∀ {K : ℝ} (hk : 0 ≤ K),
        ShortIntervals (A.sequences hk))
    (hi : ChartInverseOrder r) : ShortOrder r := by
  intro Y B hY hB h₁ h₂
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,m,K,hk,δ,hd,B₀,hinv⟩ := hi (ε/2) (half_pos he)
  have ho := hc m hk Y B hY hB h₁ h₂
  filter_upwards [hY.eventually (eventually_ge_atTop 1),
    hB.eventually (eventually_ge_atTop B₀),
    ho.eventually (gt_mem_nhds (by positivity : 0 < δ * (ε/2)))] with i hy hb hav
  let O := A.sequences hk
  have dy : 0 < (Y i : ℝ) := by exact_mod_cast hy
  have point (n : ℕ) : localNorm r (B i) n ≤ ε/2 + peak O (B i) n / δ := by
    have hp := (peak_spec O (B i)).1 n
    rcases le_total (ε/2) (localNorm r (B i) n) with h|h
    · have hh : 1 ≤ peak O (B i) n / δ := by
        rw [le_div_iff₀ hd, one_mul]
        exact hinv _ hb _ h
      linarith [(localNorm_bounds r (B i) n).2]
    · exact h.trans (le_add_of_nonneg_right (div_nonneg hp hd.le))
  have nn : 0 ≤ (∑ x ∈ Ico (Y i) (Y i + Y i), localNorm r (B i) (x+1)) / (Y i : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => (localNorm_bounds r _ _).1) dy.le
  change dist (_ : ℝ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sum_le_sum (s := Ico (Y i) (Y i + Y i)) fun x _ => point (x+1)) dy.le)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico,
      Nat.add_sub_cancel_left, ← sum_div, add_div, mul_div_cancel_left₀ _ dy.ne',
      div_right_comm]
  have ht : ordinary O (B i) (Y i) < δ * (ε/2) := hav
  have hl : ordinary O (B i) (Y i) / δ < ε/2 :=
    (div_lt_iff₀ hd).mpr (by linarith)
  unfold ordinary at hl
  linarith

theorem short_order_of_inputs
    (h : Prefix.FormulaInput) (hp : Coeff.LinearInput)
    (cs : Launch.ChartInput) (fac : Launch.FactorInput) (sv : Launch.SieveInput)
    (hi : ChartInverseOrder r) : ShortOrder r :=
  mean_of_inverse r (fun {_} m {_} hk => short_of_inputs h hp cs fac sv m hk) hi

#print axioms short_of_inputs
#print axioms mean_of_inverse
#print axioms short_order_of_inputs
#check short_order_of_inputs
#print ChartInverseOrder
#print ShortOrder
#print localNorm
#print moment
#print cubes
end
end Liouville.FixedOrder
