module
public import PushMixed

/- Two-point rank-one tests force the full correction. -/
@[expose] public section
noncomputable section
namespace DiagonalRamseyImpl.Push.Optimal
open Finset Filter Topology
set_option maxHeartbeats 4000000

def test (w : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ (μ : Bool → ℝ) (X Y : Bool → Bool → ℝ),
    (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
    (∀ i j, X i j = X j i) → (∀ i j, Y i j = Y j i) →
    (∀ i j, 0 ≤ X i j) → (∀ i j, 0 ≤ Y i j) →
    Kernel univ X → Kernel univ Y →
    w * (quad univ μ μ X + quad univ μ μ Y) ≤ quad univ μ μ (fun i j ↦ X i j * Y i j)
      + 2*w*ev univ μ (fun i ↦ V |row univ μ X i - row univ μ Y i|) + w^2

def atom (w x : ℝ) (i : Bool) := if i then x else w
def avg (p w x : ℝ) := w + p*(x-w)
def rank (w x p : ℝ) (i j : Bool) := atom w x i * atom w x j / avg p w x

lemma rank_data {p w x : ℝ} (hp : 0 < p) (hq : p < 1) (hw : 0 < w) (hx : 0 ≤ x) :
    0 < avg p w x ∧ (∀ i j, rank w x p i j = rank w x p j i) ∧
    (∀ i j, 0 ≤ rank w x p i j) ∧ Kernel univ (rank w x p) ∧
    ∀ i, row univ (atom (1-p) p) (rank w x p) i = atom w x i := by
  have ha : 0 < avg p w x := by
    unfold avg
    linarith only [mul_pos (sub_pos.mpr hq) hw, mul_nonneg hp.le hx]
  have hn (i : Bool) : 0 ≤ atom w x i := by cases i <;> simp [atom, hx, hw.le]
  refine ⟨ha, fun i j ↦ by unfold rank; rw [mul_comm], fun i j ↦
    div_nonneg (mul_nonneg (hn i) (hn j)) ha.le, ?_, ?_⟩
  · have h := kernel_of_gram (S := (univ : Finset Bool)) (univ : Finset Unit)
      (ν := fun _ ↦ (avg p w x)⁻¹) (fun _ ↦ by positivity) (fun i _ ↦ atom w x i)
    convert h using 1
    funext i j
    simp [rank, div_eq_mul_inv]
    ring
  · intro i
    rw [row,ev,Fintype.sum_bool]
    simp only [rank,atom,ite_true,Bool.false_eq_true,ite_false]
    field_simp
    unfold avg
    ring

lemma marginal {w x y : ℝ} {V : ℝ → ℝ} (hw : 0 < w) (hV : V 0 = 0)
    (h : test w V) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w*(x+y) - w^2 - x*y ≤ w*V |x-y| := by
  let a := x-w
  let b := y-w
  let c := x*y-w^2
  let d := w*(a+b) - 2*w*V |x-y|
  let P (p : ℝ) := 2*w^2*c - w^3*(a+b) - d*w^2 +
      p*(c^2-w^2*a*b-d*w*(a+b)) - p^2*d*a*b
  have hc : Continuous P := by
    unfold P
    fun_prop
  have hz : 0 ≤ P 0 := by
    apply ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    obtain ⟨h₁,h₂⟩ := hp
    obtain ⟨ha,sa,na,ka,ra⟩ := rank_data h₁ h₂ hw hx
    obtain ⟨hb,sb,nb,kb,rb⟩ := rank_data h₁ h₂ hw hy
    let μ := atom (1-p) p
    have hn (i : Bool) : 0 ≤ μ i := by cases i <;> simp [μ,atom,h₁.le,h₂.le]
    have hm : ∑ i, μ i = 1 := by rw [Fintype.sum_bool]; simp [μ,atom]
    have ht := h μ _ _ hn hm sa sb na nb ka kb
    have he : quad univ μ μ (fun i j ↦ rank w x p i j * rank w y p i j) =
        (w^2+p*c)^2 / (avg p w x * avg p w y) := by
      simp only [quad_expand,Fintype.sum_bool,μ,rank,atom,ite_true,Bool.false_eq_true,ite_false]
      field_simp
      unfold c
      ring
    rw [he] at ht
    simp only [quad,μ,ra,rb,ev,Fintype.sum_bool,atom,ite_true,Bool.false_eq_true,ite_false,
      sub_self,abs_zero,hV] at ht
    have hu : (w^2+p*d)*(avg p w x * avg p w y) ≤ (w^2+p*c)^2 := by
      rw [← le_div_iff₀ (mul_pos ha hb)]
      unfold d a b
      linarith only [ht]
    apply nonneg_of_mul_nonneg_right _ h₁
    have hi : p*P p = (w^2+p*c)^2 - (w^2+p*d)*(avg p w x*avg p w y) := by
      unfold P avg a b
      ring
    exact hi.symm ▸ sub_nonneg.mpr hu
  have he : P 0 = 2*w^2*(w*V |x-y| - (w*(x+y)-w^2-x*y)) := by
    unfold P d a b c
    ring
  rw [he] at hz
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz (by positivity))

theorem least {w : ℝ} {V : ℝ → ℝ} (hw : 0 < w) (hV : V 0 = 0)
    (h : test w V) (d : ℝ) (hd : 0 ≤ d) : huber w d ≤ V d := by
  unfold huber
  split
  next h₁ =>
    have ht := marginal hw hV h (show 0 ≤ w+d/2 by linarith) (show 0 ≤ w-d/2 by linarith)
    rw [show w+d/2-(w-d/2)=d by ring,abs_of_nonneg hd] at ht
    apply (div_le_iff₀ (by positivity : 0 < 4*w)).mpr
    linarith only [ht]
  next _ =>
    have ht := marginal hw hV h hd (le_refl 0)
    rw [sub_zero,abs_of_nonneg hd] at ht
    apply le_of_mul_le_mul_left _ hw
    linarith only [ht]

#print axioms least
end DiagonalRamseyImpl.Push.Optimal
