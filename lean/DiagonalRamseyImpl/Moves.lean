module

public import DiagonalRamseyImpl.Columns
public import DiagonalRamseyImpl.Tradeoff

/-!
# The red and blue restrictions at a pivot

For a fixed exponent we induct with a bound for *all* weights. The test on the
blue restriction changes the weights in the column neighbourhood of the pivot.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset

variable {ι : Type} {G : SimpleGraph ι} {X Y S V : Finset ι}
  {μ ν : ι → ℝ} {d s h t P L p j e w a b Q z : ℝ}

/-- Homogeneous estimate for the weighted signed incidence matrix. -/
def MatrixBound (G : SimpleGraph ι) (d s h : ℝ) (X Y : Finset ι) (L : ℝ) : Prop :=
  ∀ α β : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
    score G d s h α β X Y ≤ L * (∑ i ∈ X, α i) ^ s * (∑ j ∈ Y, β j) ^ h

theorem MatrixBound.mono (hL : MatrixBound G d s h X Y L) (hp : L ≤ P) :
    MatrixBound G d s h X Y P := by
  intro α β ha hb
  exact (hL α β ha hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (sum_nonneg fun i _ ↦ ha i) _))
    (Real.rpow_nonneg (sum_nonneg fun i _ ↦ hb i) _))

theorem failed_bound [Fintype ι] (hs : 0 < s) (hh : 0 < h) (hl : 0 ≤ L)
    (hf : ¬ MatrixBound G d s h X Y L) :
    X.Nonempty ∧ Y.Nonempty ∧ ∃ μ ν, Optimum G d s h μ ν X Y ∧ L < score G d s h μ ν X Y := by
  have hn : X.Nonempty ∧ Y.Nonempty := by
    by_contra! hbad
    apply hf
    intro α β ha hb
    have hu := mul_nonneg (mul_nonneg hl (Real.rpow_nonneg
      (sum_nonneg (s := X) fun i _ ↦ ha i) s)) (Real.rpow_nonneg
      (sum_nonneg (s := Y) fun i _ ↦ hb i) h)
    rcases X.eq_empty_or_nonempty with hx | hx
    · simpa [hx, score] using hu
    · have hy := hbad hx
      simpa [hy, score] using hu
  obtain ⟨μ, ν, ho⟩ := optimum_exists G d hs hh hn.1 hn.2
  refine ⟨hn.1, hn.2, μ, ν, ho, ?_⟩
  exact lt_of_not_ge fun he ↦ hf (MatrixBound.mono ho.bound he)

theorem Optimum.diffuse (o : Optimum G d s h μ ν X Y) (hh : 0 < h)
    (hl : 0 < L) (he : L * (Y.card : ℝ) ^ t ≤ score G d s h μ ν X Y)
    (hf : ∀ T ⊂ Y, MatrixBound G d s h X T (L * (T.card : ℝ) ^ t)) : Diffuse ν Y h t := by
  intro T ht
  rcases eq_or_ssubset_of_subset ht with rfl | hs
  · simp [o.cols]
  have hT := hf T hs μ ν o.row_nn o.col_nn
  rw [o.col_score hh ht, o.rows, Real.one_rpow, mul_one] at hT
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (sum_nonneg fun i _ ↦ o.col_nn i)).trans hT

theorem Optimum.blue_test (o : Optimum G d s h μ ν X Y) (hs : 0 < s) (hh : 0 < h)
    (hz : 0 < z) (hz' : z < 1) (hS : S ⊆ X) (hV : V ⊆ Y)
    {q m : ℝ} (eq : ∑ i ∈ S, μ i = q) (em : ∑ j ∈ V, ν j = m) (hm : 0 < m)
    (hB : MatrixBound G d s h S Y L) :
    m * (1 - z) * (score G d s h μ ν X Y * q) + z * score G d s h μ ν S V ≤
      m * (L * q ^ s * tilt m z h ^ h) := by
  classical
  have ha := boost_pos hm hz.le hz'
  have hb := sub_pos.mpr hz'
  have hn := Real.rpow_nonneg ha.le h⁻¹
  have hn' := Real.rpow_nonneg hb.le h⁻¹
  let β := scaleOn ν V (boost m z ^ h⁻¹) ((1 - z) ^ h⁻¹)
  have he : ∑ i ∈ Y, β i = tilt m z h := by
    unfold β tilt
    rw [scaleOn_sum hV, o.cols, em]
    ring
  have ht := hB μ β o.row_nn (scaleOn_nn o.col_nn hn hn')
  rw [eq, he, score_swap, scaleOn_score hV o.col_nn hn hn',
    Real.rpow_inv_rpow ha.le hh.ne', Real.rpow_inv_rpow hb.le hh.ne',
    score_swap (X := Y), score_swap (X := V), o.row_score hs hS, eq] at ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht hm.le)
  unfold boost
  field_simp
  ring

theorem Optimum.red_test (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hl : 0 ≤ L) {v : ι} (hv : v ∈ X) {q m : ℝ}
    (eq : ∑ i ∈ nb Gᶜ X v, μ i = q) (em : ∑ j ∈ V, ν j = m)
    (hR : MatrixBound G d s h (nb G X v) V L) :
    score G d s h μ ν (nb G X v) V ≤ L * (1 - q) ^ s * m ^ h := by
  have hn := sum_nonneg (s := nb G X v) fun i _ ↦ o.row_nn i
  have hq : (∑ i ∈ nb G X v, μ i) ≤ 1 - q := by
    linarith [sum_nb G hv μ, o.rows, o.row_nn v]
  have hm := sum_nonneg (s := V) fun i _ ↦ o.col_nn i
  rw [em] at hm
  have ht := hR μ ν o.row_nn o.col_nn
  rw [em] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hq hs.le) hl) (Real.rpow_nonneg hm _))

/-- If both smaller games obey their bounds, the optimum must be small.
The score of the pivot row accounts for the fact that a vertex is not its
own neighbour in either colour. -/
theorem Local.restrictions (hl : Local p j e w a b Q)
    (hp : 0 < p) (hd : 0 < d) (hs : 0 < 1 - e * w) (hh : 0 < 1 - e * j)
    (hh' : 1 - e * j < 1) (ht : 0 < t) (win : Window p d (1 - e * j) t) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type} (G : SimpleGraph ι) (X Y : Finset ι) (μ ν : ι → ℝ) (v : ι),
      let s := 1 - e * w
      let h := 1 - e * j
      let P := score G d s h μ ν X Y
      Optimum G d s h μ ν X Y → Y.Nonempty → 0 < P → Diffuse ν Y h t →
      v ∈ X → 0 < μ v → Q ≤ ∑ i ∈ nb Gᶜ X v, μ i →
      MatrixBound G d s h (nb G X v) (nb G Y v) (P * exp (-e * a)) →
      MatrixBound G d s h (nb Gᶜ X v) Y (P * exp (-e * b)) →
      P * δ ≤ (Y.card : ℝ) ^ (1 - h) := by
  obtain ⟨z, δ, hz, hz', hδ, gain⟩ := hl
  refine ⟨δ, hδ, ?_⟩
  intro ι G X Y μ ν v s h P o hY hP hf hv hμ hQ hR hB
  let V := nb G Y v
  let m := ∑ i ∈ V, ν i
  let q := ∑ i ∈ nb Gᶜ X v, μ i
  have hm : p ≤ m := hf.compare o.col_nn o.cols hY hh hh' ht hp hd win nb_sub
    (o.red_columns hs hP hv hμ)
  have hm' : m ≤ 1 := (mass_mono o.col_nn nb_sub).trans_eq o.cols
  have hq' : q ≤ 1 := (mass_mono o.row_nn nb_sub).trans_eq o.rows
  have blue := o.blue_test hs hh hz hz' nb_sub (show V ⊆ Y from nb_sub)
    (q := q) (m := m) rfl rfl (hp.trans_le hm) hB
  have red := o.red_test hs (mul_nonneg hP.le (exp_pos _).le) hv
    (q := q) (V := V) (m := m) rfl rfl hR
  have part := score_partition (G := G) (d := d) (s := s) (h := h) (μ := μ) (ν := ν) (Y := V) hv
  rw [o.col_score hh nb_sub] at part
  have err := o.singleton_le hs hh hh' hd.le (show V ⊆ Y from nb_sub) v
  have hg := mul_le_mul_of_nonneg_left (gain q m hQ hq' hm hm') hP.le
  have hsmall := mul_le_of_le_one_left
    (Real.rpow_nonneg (show 0 ≤ (Y.card : ℝ) by positivity) (1 - h)) hz'.le
  have hzerr := (mul_le_mul_of_nonneg_left err hz.le).trans hsmall
  linarith only [blue, mul_le_mul_of_nonneg_left red hz.le,
    congrArg (z * ·) part, hzerr, hg]

end DiagonalRamseyImpl
