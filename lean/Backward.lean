import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The scalar backward implication used in the backward uniqueness argument.
The Hilbert space construction providing the hypotheses is separate.
Checked with Lean 4.24.0 and the project's pinned Mathlib.
-/
namespace Liouville.FourPoint
open Filter Finset Topology
noncomputable section

def transform (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), (n.choose j : ℝ) * w j

theorem pascal (w : ℕ → ℝ) (n : ℕ) :
    transform w (n+1) = transform (fun j => w j + w (j+1)) n := by
  unfold transform
  rw [sum_range_succ' _ (n+1)]
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, mul_add]
  rw [sum_add_distrib, sum_add_distrib]
  have hs : (∑ j ∈ range (n+1), (n.choose (j+1) : ℝ) * w (j+1)) + w 0 =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * w j := by
    have he := sum_range_succ' (fun i => (n.choose i : ℝ) * w i) (n+1)
    rw [sum_range_succ _ (n+1)] at he
    simpa [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] using he.symm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith

/-- A binomial transform cannot have a nontrivial finite initial
    segment followed by zeros if the original sequence decays. -/
theorem backward (N : ℕ) (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 0))
    (hz : ∀ n ≥ N, transform w n = 0) : ∀ n, w n = 0 := by
  induction N generalizing w with
  | zero =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn := hz n (Nat.zero_le _)
      unfold transform at hn
      rw [sum_range_succ, sum_eq_zero (s := range n) (fun j hj => by
        rw [ih j (mem_range.mp hj), mul_zero])] at hn
      simpa using hn
  | succ N ih =>
    have ha : Tendsto (fun n => w n + w (n+1)) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_def] using
        hw.add (hw.comp (tendsto_add_atTop_nat 1))
    have h := ih _ ha (fun n hn => by rw [← pascal]; exact hz _ (Nat.succ_le_succ hn))
    have eq (j : ℕ) : |w j| = |w 0| := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [show w (j+1) = -w j by linarith [h j], abs_neg, hj]
    have hc : Tendsto (fun j => |w j|) atTop (𝓝 |w 0|) :=
      (tendsto_const_nhds (x := |w 0|)).congr (fun j => (eq j).symm)
    have h0 := tendsto_nhds_unique hc hw.abs
    intro j
    exact abs_eq_zero.mp (by rw [eq, h0, abs_zero])

theorem two_pow_bound (j : ℕ) : 2^j ≤ (2*j).choose j := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    calc
      (j + 1) * (2 ^ j * 2) = 2 * (j+1) * 2^j := by ring
      _ ≤ 2 * (2*j+1) * j.centralBinom :=
        Nat.mul_le_mul (by omega) ih

theorem decay {w : ℕ → ℝ} {C : ℝ} {N : ℕ} (pos : ∀ j, 0 ≤ w j)
    (upper : ∀ n ≥ N, transform w n ≤ C * (4/3)^n) : Tendsto w atTop (𝓝 0) := by
  have hh : ∀ᶠ j in atTop, w j ≤ C * ((8/9 : ℝ)^j) := by
    filter_upwards [eventually_ge_atTop N] with j hj
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^j)
    calc
      (2:ℝ)^j * w j ≤ ((2*j).choose j : ℝ) * w j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast two_pow_bound j) (pos _)
      _ ≤ transform w (2*j) := by
        unfold transform
        exact single_le_sum
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos k))
          (mem_range.mpr (by omega))
      _ ≤ C * (4/3)^(2*j) := upper _ (by omega)
      _ = (2:ℝ)^j * (C * (8/9)^j) := by
        rw [pow_mul, mul_left_comm, ← mul_pow]
        norm_num
  have hc : Tendsto (fun j : ℕ => C * (8/9:ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num : (8:ℝ)/9 < 1)).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall pos) hh

theorem backward_orthogonality (N : ℕ) (C : ℝ) (a b w : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (haa : ∀ n ≥ N, transform a n ≤ C * (4/3)^n)
    (hbb : ∀ n ≥ N, transform b n ≤ C * (4/3)^n)
    (cs : ∀ j, w j ^ 2 ≤ a j * b j)
    (cross : ∀ n ≥ N, transform w n = 0) : ∀ j, w j = 0 := by
  apply backward N w _ cross
  have ht : Tendsto (fun j => a j + b j) atTop (𝓝 0) := by
    simpa using (decay ha haa).add (decay hb hbb)
  have hl : Tendsto (fun j => -(a j + b j)) atTop (𝓝 0) := by simpa using ht.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl ht
  · intro j
    nlinarith [ha j, hb j, cs j, sq_nonneg (a j - b j)]
  · intro j
    nlinarith [ha j, hb j, cs j, sq_nonneg (a j - b j)]

#print axioms backward_orthogonality
end
end Liouville.FourPoint
