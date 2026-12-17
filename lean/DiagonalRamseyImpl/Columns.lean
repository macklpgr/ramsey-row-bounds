module

public import DiagonalRamseyImpl.Optimum

/-!
# From a positive row to many red columns

Maximality under deletion of columns controls the total mass on small sets.
This lets us compare a row average with respect to the powered weights to the
ordinary probability of its red neighbourhood.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

theorem power_cancel {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s < 1)
    (h : u ≤ v ^ (1 - s) * u ^ s) : u ≤ v := by
  rcases hu.eq_or_lt with rfl | hu
  · exact hv
  apply (Real.rpow_le_rpow_iff hu.le hv (sub_pos.mpr hs)).mp
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu s)
  rwa [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]

/-- Column subset restriction at the optimum. -/
def Diffuse {ι : Type} (ν : ι → ℝ) (Y : Finset ι) (h t : ℝ) : Prop :=
  ∀ T ⊆ Y, (Y.card : ℝ) ^ t * (∑ i ∈ T, ν i) ≤
    (T.card : ℝ) ^ t * (∑ i ∈ T, ν i) ^ h

/-- Two auxiliary cutoffs for the comparison of column masses. -/
def Window (p d h t : ℝ) : Prop :=
  ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ ^ t = η ^ (1 - h) ∧
    p ^ h < d * (1 - η) * δ ^ (1 - h)

theorem eventually_window {p d j : ℝ} (hp : 0 < p) (hd : p < d) (hj : 1 < j) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Window p d (1 - e * j) (e * (j - 1)) := by
  have hd0 := hp.trans hd
  let η := (d - p) / (2 * d)
  let δ := η ^ (j / (j - 1))
  have hη : 0 < η := div_pos (sub_pos.mpr hd) (by positivity)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hη _
  have hx : p < d * (1 - η) := by
    unfold η
    field_simp
    linarith
  have cl : Continuous (fun e : ℝ ↦ p ^ (1 - e * j)) := by fun_prop (disch := exact hp.ne')
  have cr : Continuous (fun e : ℝ ↦ d * (1 - η) * δ ^ (1 - (1 - e * j))) := by
    fun_prop (disch := exact hδ.ne')
  have hh : ∀ᶠ e in 𝓝[>] (0 : ℝ), p ^ (1 - e * j) < d * (1 - η) * δ ^ (1 - (1 - e * j)) :=
    (cl.continuousWithinAt.eventually_lt cr.continuousWithinAt (by simpa using hx))
  filter_upwards [hh] with e he
  refine ⟨η, δ, hη, hδ, ?_, he⟩
  unfold δ
  rw [← Real.rpow_mul hη.le]
  congr 1
  have : 0 < j - 1 := by linarith
  field_simp
  ring

variable {ι : Type} {G : SimpleGraph ι} {X Y S V : Finset ι} {μ ν : ι → ℝ}
  {p d s h t η δ : ℝ}

theorem mass_mono (hn : ∀ i, 0 ≤ ν i) (hS : S ⊆ Y) :
    ∑ i ∈ S, ν i ≤ ∑ i ∈ Y, ν i :=
  sum_le_sum_of_subset_of_nonneg hS fun i _ _ ↦ hn i

private theorem Diffuse.small (hf : Diffuse ν Y h t) (hn : ∀ i, 0 ≤ ν i)
    (hY : Y.Nonempty) (hh : h < 1) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (he : δ ^ t = η ^ (1 - h))
    (hS : S ⊆ Y) (hc : (S.card : ℝ) ≤ δ * Y.card) :
    ∑ i ∈ S, ν i ≤ η := by
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hu := sum_nonneg (s := S) fun i _ ↦ hn i
  apply power_cancel hu hη.le hh
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy t)
  calc
    _ ≤ _ := hf S hS
    _ ≤ (δ * Y.card) ^ t * (∑ i ∈ S, ν i) ^ h :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hc ht.le)
        (Real.rpow_nonneg hu _)
    _ = _ := by rw [Real.mul_rpow hδ.le hy.le, he]; ring

private theorem light_power {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hs : 0 < h) (hs' : h < 1) (hl : x * L ≤ 1) :
    x * L ^ (1 - h) ≤ x ^ h := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hs.ne']
  have ht := Real.rpow_le_rpow (mul_nonneg hx.le hL) hl (sub_nonneg.mpr hs'.le)
  rw [Real.mul_rpow hx.le hL, Real.one_rpow] at ht
  calc
    _ = x ^ h * (x ^ (1 - h) * L ^ (1 - h)) := by
      rw [← mul_assoc, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) ht

private theorem Diffuse.lower (hf : Diffuse ν Y h t) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (hY : Y.Nonempty) (hh : 0 < h) (hh' : h < 1) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (he : δ ^ t = η ^ (1 - h)) :
    (1 - η) * (δ * Y.card) ^ (1 - h) ≤ ∑ i ∈ Y, ν i ^ h := by
  classical
  let L := δ * Y.card
  let T := Y.filter fun i ↦ 1 < ν i * L
  have hL : 0 ≤ L := by unfold L; positivity
  have hT : T ⊆ Y := filter_subset _ _
  have hc : (T.card : ℝ) ≤ L := by
    calc
      _ = ∑ _ ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ T, ν i * L := sum_le_sum fun i hi ↦ (mem_filter.mp hi).2.le
      _ = (∑ i ∈ T, ν i) * L := (sum_mul _ _ _).symm
      _ ≤ L := mul_le_of_le_one_left hL ((mass_mono hn hT).trans_eq hw)
  have hm := hf.small hn hY hh' ht hη hδ he hT hc
  have hm' : 1 - η ≤ ∑ i ∈ Y \ T, ν i := by
    linarith [sum_sdiff (f := ν) hT]
  calc
    _ ≤ (∑ i ∈ Y \ T, ν i) * L ^ (1 - h) :=
      mul_le_mul_of_nonneg_right hm' (Real.rpow_nonneg hL _)
    _ ≤ ∑ i ∈ Y \ T, ν i ^ h := by
      rw [sum_mul]
      refine sum_le_sum fun i hi ↦ light_power (hn i) hL hh hh' ?_
      exact le_of_not_gt fun hgt ↦ (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hgt⟩)
    _ ≤ _ := mass_mono (fun i ↦ Real.rpow_nonneg (hn i) h) sdiff_subset

theorem Diffuse.compare (hf : Diffuse ν Y h t) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (hY : Y.Nonempty) (hh : 0 < h) (hh' : h < 1) (ht : 0 < t)
    (hp : 0 < p) (hd : 0 < d) (win : Window p d h t) (hV : V ⊆ Y)
    (hred : d * ∑ i ∈ Y, ν i ^ h ≤ ∑ i ∈ V, ν i ^ h) :
    p ≤ ∑ i ∈ V, ν i := by
  obtain ⟨η, δ, hη, hδ, he, ht'⟩ := win
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hm := sum_nonneg (s := V) fun i _ ↦ hn i
  apply (Real.rpow_le_rpow_iff hp.le hm hh).mp
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy (1 - h))
  calc
    _ ≤ (Y.card : ℝ) ^ (1 - h) * (d * (1 - η) * δ ^ (1 - h)) :=
      mul_le_mul_of_nonneg_left ht'.le (by positivity)
    _ = d * ((1 - η) * (δ * Y.card) ^ (1 - h)) := by
      rw [Real.mul_rpow hδ.le hy.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.lower hn hw hY hh hh' ht hη hδ he) hd.le
    _ ≤ _ := hred
    _ ≤ _ := sum_powers V hn hh hh'.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hV)
        (sub_nonneg.mpr hh'.le)) (Real.rpow_nonneg hm _)

theorem Optimum.red_columns (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hpos : 0 < score G d s h μ ν X Y) {v : ι} (hv : v ∈ X) (hm : 0 < μ v) :
    d * ∑ i ∈ Y, ν i ^ h ≤ ∑ i ∈ nb G Y v, ν i ^ h := by
  classical
  have hrow := o.row_score hs (singleton_subset_iff.mpr hv)
  rw [sum_singleton] at hrow
  have ht : 0 < score G d s h μ ν {v} Y := hrow.symm ▸ mul_pos hpos hm
  have eq : score G d s h μ ν {v} Y =
      μ v ^ s * ((∑ i ∈ nb G Y v, ν i ^ h) - d * ∑ i ∈ Y, ν i ^ h) := by
    rw [score, sum_singleton, nb, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : G.Adj v i <;> simp [link, hi] <;> ring
  rw [eq] at ht
  exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right ht (Real.rpow_nonneg hm.le _)))

/-- The diagonal error in the row partition is bounded independently of the
sizes of the two sets, apart from the column power-sum factor. -/
theorem Optimum.singleton_le (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hh : 0 < h) (hh' : h < 1) (hd : 0 ≤ d) (hV : V ⊆ Y) (v : ι) :
    score G d s h μ ν {v} V ≤ (Y.card : ℝ) ^ (1 - h) := by
  have hμ := Real.rpow_le_rpow (o.row_nn v) (show μ v ≤ 1 from o.row.1.2 v) hs.le
  rw [Real.one_rpow] at hμ
  rw [score, sum_singleton]
  calc
    _ ≤ ∑ i ∈ V, ν i ^ h := by
      refine sum_le_sum fun i _ ↦ ?_
      have hn := Real.rpow_nonneg (o.col_nn i) h
      exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (o.row_nn v) s) hn)
        ((sub_le_self _ hd).trans (link_le _ _ _))).trans (mul_le_of_le_one_left hn hμ)
    _ ≤ ∑ i ∈ Y, ν i ^ h := mass_mono (fun i ↦ Real.rpow_nonneg (o.col_nn i) h) hV
    _ ≤ _ := by simpa [o.cols] using sum_powers Y o.col_nn hh hh'.le

end DiagonalRamseyImpl
