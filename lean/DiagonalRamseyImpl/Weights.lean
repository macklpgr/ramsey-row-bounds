module

public import DiagonalRamseyImpl.Concentration

/-!
# Chaining different row weights

Fix a family of candidate affine bounds for all red and blue clique orders.
We work on any host satisfying those bounds with common additive constant
`C` in the logarithm. A density estimate saves an arbitrary *fixed* amount
from that constant as `C` tends to infinity. This convention makes all
the estimates uniform over hosts and over clique orders.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

/-- An affine Ramsey bound on all subsets of a host. -/
def Plane {n : ℕ} (G : SimpleGraph (Fin n)) (C a b : ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (k l : ℕ), Avoid G S k → Avoid Gᶜ S l →
    (S.card : ℝ) ≤ exp (a * k + b * l + C)

/-- Use each candidate bound in both colour orientations. -/
def Fits {n : ℕ} (Γ : Set (ℝ × ℝ)) (G : SimpleGraph (Fin n)) (C : ℝ) : Prop :=
  ∀ x ∈ Γ, Plane G C x.1 x.2 ∧ Plane Gᶜ C x.1 x.2

/-- Bounds available as consequences of the candidate family. -/
def Supported (Γ : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ (C : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C → Plane G C a b

/-- A stronger estimate when the red density is high. -/
def Density (Γ : Set (ℝ × ℝ)) (p a b : ℝ) : Prop :=
  ∀ L : ℝ, ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
    ∀ (S : Finset (Fin n)) (k l : ℕ), Avoid G S k → Avoid Gᶜ S l → Dense G S p →
      (S.card : ℝ) ≤ exp (a * k + b * l + C - L)

/-- The weighted estimate. The order of the small parameters keeps the
column comparison valid simultaneously at every weight in a finite chain. -/
def Weighted (Γ : Set (ℝ × ℝ)) (p w a b c : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ L : ℝ,
    ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
      ∀ (X Y : Finset (Fin n)) (k m l : ℕ), Game G X Y k m l →
        MatrixBound G (p - r / 2) (1 - e * w) (1 - e * (1 + r)) X Y
          (allowance e (1 + r) a b c ((1 + w) * C - L) k m l Y)

variable {Γ : Set (ℝ × ℝ)} {p r e j w a b c a₀ b₀ w₀ Q u v : ℝ}

theorem Fits.swap {n : ℕ} {G : SimpleGraph (Fin n)} {C : ℝ} (h : Fits Γ G C) :
    Fits Γ Gᶜ C := by
  intro x hx
  simpa only [compl_compl] using And.intro (h x hx).2 (h x hx).1

theorem Supported.mono (h : Supported Γ a₀ b₀) (ha : a₀ ≤ a) (hb : b₀ ≤ b) :
    Supported Γ a b := by
  intro C n G hf S k l hk hl
  refine (h C G hf S k l hk hl).trans (exp_le_exp.mpr ?_)
  gcongr

private theorem terminal_bound (hw : 0 < w) (he : 0 < e) (ht : 0 < e * (j - 1))
    (hbase : Supported Γ a c) (hb : 0 ≤ b) (L δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
      ∀ (X Y : Finset (Fin n)) (k m l : ℕ), Game G X Y k m l →
      (Y.card : ℝ) ^ (1 - (1 - e * j)) ≤
        allowance e j a b c ((1 + w) * C - L) k m l Y * δ := by
  filter_upwards [eventually_ge_atTop ((e * L - log δ) / (e * w))] with C hC
  intro n G hf X Y k m l g
  have hc := (div_le_iff₀ (mul_pos he hw)).mp hC
  have hy := hbase C G hf Y k l (g.red.mono subset_union_right) g.blueY
  unfold allowance
  rw [show 1 - (1 - e * j) = e + e * (j - 1) by ring,
    Real.rpow_add_of_nonneg (by positivity) he.le ht.le, mul_right_comm _ _ δ]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  refine (Real.rpow_le_rpow (by positivity) hy he.le).trans ?_
  rw [← exp_mul, ← exp_log hδ, ← exp_add, exp_le_exp]
  unfold budget
  linarith only [hc, mul_nonneg (mul_nonneg he.le hb) (Nat.cast_nonneg (α := ℝ) m)]

private theorem weighted_of_pivots (hp : 0 < p) (hw : 0 < w) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (hQ' : Q < 1) (hbase : Supported Γ a c) (fe : Feasible p w a b Q)
    (pivot : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ L : ℝ,
      ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
        Pivots G (p - r / 2) (1 + r) e w a b c ((1 + w) * C - L) Q) :
    Weighted Γ p w a b c := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    fe.local_gain hp hw hQ hQ', pivot] with r hr hr' hloc hpiv
  change 0 < r at hr
  change r < p at hr'
  have hp' : 0 < p - r := by linarith
  have hd : p - r < p - r / 2 := by linarith
  have hj : 1 < 1 + r := by linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr (show 0 < 1 + r by linarith))),
    hloc, hpiv, eventually_window hp' hd hj] with e he hs hh hl hpi win
  change 0 < e at he
  have ht := mul_pos he (sub_pos.mpr hj)
  obtain ⟨δ, hδ, run⟩ := hl.run hp' (hp'.trans hd)
    (sub_pos.mpr ((lt_div_iff₀ hw).mp hs))
    (sub_pos.mpr ((lt_div_iff₀ (show 0 < 1 + r by linarith)).mp hh))
    (sub_lt_self _ (by positivity)) ht win
  intro L
  filter_upwards [terminal_bound hw he ht hbase hb L δ hδ, hpi L] with C hy hv
  intro n G hf
  exact run G c _ (hy G hf) (hv G hf)

/-- Initial weight. Every positive row is an eligible pivot. -/
theorem Weighted.start (hp : 0 < p) (hw : 0 < w) (hb : 0 ≤ b)
    (hbase : Supported Γ a c) (fe : Feasible p w a b 0) : Weighted Γ p w a b c := by
  apply weighted_of_pivots hp hw hb le_rfl zero_lt_one hbase fe
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦
    Eventually.of_forall fun _ _ _ _ ↦ zero_pivots _ _ _ _ _ _ _ _ _

/-- Raise the row weight using a dense-subgraph estimate. The tradeoff at
the new weight need only hold above `Q`. -/
theorem Weighted.raise (old : Weighted Γ p w₀ a₀ b₀ c) (inner : Density Γ r u v)
    (hp : 0 < p) (hw : 0 < w) (hw' : w₀ < w) (hb : 0 ≤ b)
    (hr : r < 1) (hQ : 0 ≤ Q) (hQ' : Q < 1) (hgap : Q < 1 - r)
    (hbase : Supported Γ a c) (fe : Feasible p w a b Q)
    (ha' : a₀ + (w - w₀) * u ≤ a) (hb' : b₀ + (w - w₀) * v ≤ b) :
    Weighted Γ p w a b c := by
  let η := (1 - r - Q) / (2 * (1 - r))
  have hr' := sub_pos.mpr hr
  have hη : 0 < η := div_pos (sub_pos.mpr hgap) (by positivity)
  have hη' : η < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hcut : Q ≤ (1 - η) * (1 - r) := by
    unfold η
    field_simp
    linarith
  apply weighted_of_pivots hp hw hb hQ hQ' hbase fe
  filter_upwards [old] with ρ hρ
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)), hρ] with e he hs hprev
  change 0 < e at he
  intro L
  filter_upwards [inner 0, hprev (L - w * log η)] with C hd h₀
  intro n G hf
  apply raised_pivots hw' he (sub_pos.mpr ((lt_div_iff₀ hw).mp hs)) hw hη hη' hr
    hcut ha' hb' (h₀ G hf)
  simpa only [sub_zero] using hd G hf

end DiagonalRamseyImpl
