module

public import DiagonalRamseyImpl.Question
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Weighted pivots and ordinary induced subgraphs

The row weights used later need not be comparable. If every pivot has small blue
mass, grow a set by adding vertices whose blue degree into it is small. This
works until the set has substantial mass, even when the weights are uneven.
-/

@[expose] public section

noncomputable section
namespace DiagonalRamseyImpl

open Finset
open scoped Classical

variable {ι : Type} {G : SimpleGraph ι} {X Y S : Finset ι} {v : ι} {k : ℕ}

/-- Exclude a clique on a specified vertex set. -/
def Avoid (G : SimpleGraph ι) (X : Finset ι) (k : ℕ) : Prop :=
  ∀ S ⊆ X, ¬ G.IsNClique k S

theorem Avoid.mono (h : Avoid G X k) (s : Y ⊆ X) : Avoid G Y k :=
  fun T ht ↦ h T (ht.trans s)

theorem Avoid.pos (h : Avoid G X k) : 0 < k :=
  Nat.pos_of_ne_zero fun he ↦ h ∅ (empty_subset _) (by simp [he])

/-- Neighbours of a pivot restricted to a set. -/
def nb (G : SimpleGraph ι) (X : Finset ι) (v : ι) : Finset ι :=
  X.filter (G.Adj v)

@[simp] theorem mem_nb {u : ι} : u ∈ nb G X v ↔ u ∈ X ∧ G.Adj v u := mem_filter

theorem nb_sub : nb G X v ⊆ X := filter_subset _ _

theorem Avoid.step (h : Avoid G X (k + 1)) (hv : v ∈ X) :
    Avoid G (nb G X v) k := by
  intro T ht hc
  exact h (insert v T) (insert_subset hv (ht.trans nb_sub))
    (hc.insert fun _ hi ↦ (mem_nb.mp (ht hi)).2)

theorem nb_union [DecidableEq ι] (G : SimpleGraph ι) (X Y : Finset ι) (v : ι) :
    nb G (X ∪ Y) v = nb G X v ∪ nb G Y v := by
  ext
  simp [or_and_right]

/-- Row partition, with the pivot kept separately. -/
theorem sum_nb (G : SimpleGraph ι) (hv : v ∈ X) (f : ι → ℝ) :
    ∑ i ∈ nb G X v, f i + ∑ i ∈ nb Gᶜ X v, f i + f v = ∑ i ∈ X, f i := by
  have eq : f v = ∑ i ∈ X, if v = i then f i else 0 := by simp [hv]
  conv_lhs => rhs; rw [eq]
  rw [nb, nb, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : v = i
  · subst i; simp
  · by_cases hi : G.Adj v i <;> simp [SimpleGraph.compl_adj, hi, h]

/-- Incidence matrix with a zero diagonal. -/
def link (G : SimpleGraph ι) (v i : ι) : ℝ := if G.Adj v i then 1 else 0

theorem link_symm (G : SimpleGraph ι) (i j : ι) : link G i j = link G j i := by
  unfold link
  rw [G.adj_comm]

theorem link_nonneg (G : SimpleGraph ι) (v i : ι) : 0 ≤ link G v i := by
  unfold link; split <;> simp

theorem link_le (G : SimpleGraph ι) (v i : ι) : link G v i ≤ 1 := by
  unfold link; split <;> simp

theorem sum_link (G : SimpleGraph ι) (X : Finset ι) (v : ι) :
    ∑ i ∈ X, link G v i = ((nb G X v).card : ℝ) := by
  rw [nb, ← sum_boole]
  rfl

/-- Twice the edge count. -/
def edges (G : SimpleGraph ι) (X : Finset ι) : ℝ := ∑ i ∈ X, ∑ j ∈ X, link G i j

theorem edges_eq (G : SimpleGraph ι) (X : Finset ι) :
    edges G X = ∑ i ∈ X, ((nb G X i).card : ℝ) := by simp only [edges, sum_link]

theorem edges_add (G : SimpleGraph ι) (X : Finset ι) :
    edges G X + edges Gᶜ X + X.card = (X.card : ℝ) ^ 2 := by
  rw [edges_eq, edges_eq]
  have h : ∑ i ∈ X, (((nb G X i).card : ℝ) + (nb Gᶜ X i).card + 1) =
      ∑ _ ∈ X, (X.card : ℝ) := by
    refine sum_congr rfl fun i hi ↦ ?_
    simpa using sum_nb G hi (fun _ ↦ (1 : ℝ))
  simpa [sum_add_distrib, sq] using h

/-- Red density at least `p` up to the diagonal. A missing blue edge includes
the case of a repeated vertex. -/
def Dense (G : SimpleGraph ι) (X : Finset ι) (p : ℝ) : Prop :=
  edges Gᶜ X ≤ (1 - p) * (X.card : ℝ) ^ 2

theorem blue_large {p : ℝ} (h : ¬ Dense G X p) :
    ∃ v ∈ X, (1 - p) * X.card < ((nb Gᶜ X v).card : ℝ) := by
  unfold Dense at h
  rw [edges_eq] at h
  apply exists_lt_of_sum_lt (f := fun _ ↦ (1 - p) * X.card)
  rw [sum_const, nsmul_eq_mul]
  linarith

variable [DecidableEq ι]

theorem edges_insert (G : SimpleGraph ι) (hv : v ∉ S) :
    edges G (insert v S) = edges G S + 2 * ∑ i ∈ S, link G v i := by
  simp only [edges, sum_insert hv, sum_add_distrib]
  have hh : ∑ i ∈ S, link G i v = ∑ i ∈ S, link G v i :=
    sum_congr rfl fun i _ ↦ link_symm G i v
  have hz : link G v v = 0 := by simp [link]
  rw [hh, hz]; ring

/-- If every dense subset has small mass, some active pivot has large blue mass.
The gap between `Q` and `1 - p` pays for omitting the vertices already selected. -/
theorem exists_pivot {μ : ι → ℝ} {Q η p : ℝ}
    (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    (hp : p < 1) (he : η < 1) (hg : Q ≤ (1 - η) * (1 - p))
    (hs : ∀ S ⊆ X, Dense G S p → ∑ i ∈ S, μ i ≤ η) :
    ∃ v ∈ X, 0 < μ v ∧ Q ≤ ∑ i ∈ nb Gᶜ X v, μ i := by
  let F := X.powerset.filter fun S ↦ Dense G S p ∧ ∀ i ∈ S, 0 < μ i
  have hF : (∅ : Finset ι) ∈ F := by
    apply mem_filter.mpr
    simp [Dense, edges]
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image card ⟨∅, hF⟩
  simp only [F, mem_filter, mem_powerset] at hS
  obtain ⟨sX, hd, ha⟩ := hS
  have hmass : 1 - η ≤ ∑ i ∈ X \ S, μ i := by
    linarith [sum_sdiff (f := μ) sX, hs S sX hd]
  have hout : ∀ v ∈ X \ S, 0 < μ v → (1 - p) * S.card < ∑ i ∈ S, link Gᶜ v i := by
    intro v hv hμ
    obtain ⟨hvx, hnS⟩ := mem_sdiff.mp hv
    by_contra! h
    have hi : Dense G (insert v S) p := by
      unfold Dense at hd ⊢
      rw [edges_insert _ hnS, card_insert_of_notMem hnS, Nat.cast_add, Nat.cast_one]
      linarith
    have hiF : insert v S ∈ F := by
      simp only [F, mem_filter, mem_powerset]
      refine ⟨insert_subset hvx sX, hi, fun i h ↦ ?_⟩
      rcases mem_insert.mp h with rfl | hm
      · exact hμ
      · exact ha i hm
    have := hmax _ hiF
    rw [card_insert_of_notMem hnS] at this
    omega
  by_contra! hbad
  have hslt : (∑ i ∈ X \ S, μ i) * ((1 - p) * S.card) <
      ∑ i ∈ X \ S, μ i * ∑ j ∈ S, link Gᶜ i j := by
    rw [sum_mul]
    apply sum_lt_sum
    · intro i hi
      rcases (hn i).eq_or_lt with hz | hz
      · simp [← hz]
      · exact (mul_lt_mul_of_pos_left (hout _ hi hz) hz).le
    · obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero
        (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr he) hmass))
      have hμ := (hn i).lt_of_ne (Ne.symm hne)
      exact ⟨i, hi, mul_lt_mul_of_pos_left (hout _ hi hμ) hμ⟩
  have hle : (∑ i ∈ X \ S, μ i * ∑ j ∈ S, link Gᶜ i j) ≤ (S.card : ℝ) * Q := by
    simp_rw [mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj ↦ ?_
    calc
      _ ≤ ∑ i ∈ X, μ i * link Gᶜ i j :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ ↦
          mul_nonneg (hn i) (link_nonneg _ _ _)
      _ = ∑ i ∈ nb Gᶜ X j, μ i := by
        rw [nb, sum_filter]
        exact sum_congr rfl fun i _ ↦ by rw [link_symm]; simp [link]
      _ ≤ Q := (hbad j (sX hj) (ha _ hj)).le
  apply (not_lt_of_ge _ (hslt.trans_le hle))
  calc
    _ ≤ (S.card : ℝ) * ((1 - η) * (1 - p)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (1 - η) * ((1 - p) * S.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (mul_nonneg (by linarith) (by positivity))

end DiagonalRamseyImpl
