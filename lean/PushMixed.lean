module
public import PushKernels

/- A row-adaptive product correction for two symmetric Schur kernels. -/
@[expose] public section
noncomputable section
namespace DiagonalRamseyImpl.Push
open Finset
set_option maxHeartbeats 1800000
variable {ι : Type} {S : Finset ι} {μ : ι → ℝ} {X Y : ι → ι → ℝ}

def ev (S : Finset ι) (μ f : ι → ℝ) := ∑ i ∈ S, μ i * f i
def row (S : Finset ι) (μ : ι → ℝ) (X : ι → ι → ℝ) (v : ι) := ev S μ (X v)
def quad (S : Finset ι) (μ ν : ι → ℝ) (X : ι → ι → ℝ) := ev S μ (row S ν X)

lemma quad_expand (S : Finset ι) (μ ν : ι → ℝ) (X : ι → ι → ℝ) :
    quad S μ ν X = ∑ v ∈ S, ∑ i ∈ S, μ v * ν i * X v i := by
  simp only [quad,row,ev,mul_sum,mul_assoc]

lemma quad_swap (hy : ∀ i j, Y i j = Y j i) (S : Finset ι) (μ ν : ι → ℝ) :
    quad S μ ν Y = quad S ν μ Y := by
  rw [quad_expand,quad_expand,sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by rw [hy,mul_comm (μ i)]

lemma center (hy : ∀ i j, Y i j = Y j i) (hY : Kernel S Y) (μ : ι → ℝ) (t : ℝ) :
    Positive S (fun v i ↦ Y v i - t * row S μ Y v - t * row S μ Y i + t^2 * quad S μ μ Y) := by
  intro f
  let r := t * ∑ i ∈ S, f i
  have h := hY.positive (fun i ↦ f i - r * μ i)
  have he : 0 ≤ quad S f f Y - r * quad S f μ Y - r * quad S μ f Y + r^2 * quad S μ μ Y := by
    refine h.trans_eq ?_
    simp only [quad_expand,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [quad_swap hy S μ f] at he
  have ha : (∑ v ∈ S, ∑ i ∈ S, f v * f i * (t * row S μ Y v)) = r * quad S f μ Y := by
    unfold r quad ev
    rw [mul_comm (t * _),sum_mul]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← mul_assoc,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hb : (∑ v ∈ S, ∑ i ∈ S, f v * f i * (t * row S μ Y i)) = r * quad S f μ Y := by
    rw [← ha,sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hc : (∑ v ∈ S, ∑ i ∈ S, f v * f i * (t^2 * quad S μ μ Y)) = r^2 * quad S μ μ Y := by
    simp only [← sum_mul,← mul_sum]
    unfold r
    ring
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,ha,hb,hc]
  rwa [← quad_expand]

theorem centered_product (hx : ∀ i j, X i j = X j i) (hy : ∀ i j, Y i j = Y j i)
    (hX : Kernel S X) (hY : Kernel S Y) (μ : ι → ℝ) (t : ℝ) :
    2*t*ev S μ (fun i ↦ row S μ X i * row S μ Y i) ≤
      quad S μ μ (fun i j ↦ X i j * Y i j) + t^2 * quad S μ μ X * quad S μ μ Y := by
  have h := hX.schur (center hy hY μ t) μ
  have ha : (∑ v ∈ S, ∑ i ∈ S, μ v * μ i * (X v i * (t * row S μ Y v))) =
      t*ev S μ (fun i ↦ row S μ X i * row S μ Y i) := by
    rw [ev,mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold row ev
    conv_rhs => rw [sum_mul,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hb : (∑ v ∈ S, ∑ i ∈ S, μ v * μ i * (X v i * (t * row S μ Y i))) =
      t*ev S μ (fun i ↦ row S μ X i * row S μ Y i) := by
    rw [← ha,sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [hx]; ring
  have hc : (∑ v ∈ S, ∑ i ∈ S, μ v * μ i * (X v i * (t^2 * quad S μ μ Y))) =
      t^2 * quad S μ μ X * quad S μ μ Y := by
    rw [quad_expand S μ μ X,mul_sum,sum_mul]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,ha,hb,hc] at h
  rw [quad_expand S μ μ (fun i j ↦ X i j * Y i j)]
  linarith only [h]

/-- The pointwise least correction depending only on the absolute difference. -/
def huber (w d : ℝ) := if d ≤ 2*w then d^2/(4*w) else d-w

lemma huber_chord {w s r x y : ℝ} (hw : 0 < w) (hs : s ≤ r)
    (hr : 2*w ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*s*(x+y) - 2*r*huber w |x-y| - s^2 ≤ 4*x*y := by
  have hr0 : 0 ≤ r := by linarith
  have hd : |x-y| ≤ x+y := by rw [abs_le]; constructor <;> linarith
  unfold huber
  split
  next h =>
    have h₀ : 0 ≤ |x-y|^2/(4*w) := by positivity
    have h₁ : 4*w*(|x-y|^2/(4*w)) = |x-y|^2 := by field_simp
    linarith only [h₁,mul_le_mul_of_nonneg_right hr h₀,sq_abs (x-y),sq_nonneg (x+y-s)]
  next h =>
    rcases le_total |x-y| r with hd' | hd'
    · linarith only [sq_abs (x-y),sq_nonneg (x+y-s),
        mul_le_mul_of_nonneg_right hd' (abs_nonneg (x-y)),
        mul_le_mul_of_nonneg_right (le_of_not_ge h) hr0]
    · have h₁ : 0 ≤ x+y-s-(|x-y|-r) := by linarith
      have h₂ : 0 ≤ x+y-s+(|x-y|-r) := by linarith
      linarith only [mul_nonneg h₁ h₂,mul_le_mul_of_nonneg_right hr hr0,sq_abs (x-y)]

/-- All positive scales, arbitrary subprobabilities. Only row sums need be nonnegative. -/
theorem sharp_product (hx : ∀ i j, X i j = X j i) (hy : ∀ i j, Y i j = Y j i)
    (hX : Kernel S X) (hY : Kernel S Y)
    (nx : ∀ i ∈ S, 0 ≤ row S μ X i) (ny : ∀ i ∈ S, 0 ≤ row S μ Y i)
    (hn : ∀ i, 0 ≤ μ i) (hm : ∑ i ∈ S, μ i ≤ 1) {w : ℝ} (hw : 0 < w) :
    0 ≤ quad S μ μ (fun i j ↦ X i j * Y i j)
      - w * (quad S μ μ X + quad S μ μ Y)
      + 2*w * ev S μ (fun v ↦ huber w |row S μ X v - row S μ Y v|) + w^2 := by
  let s := quad S μ μ X + quad S μ μ Y
  let r := max s (2*w)
  let d := ev S μ (fun v ↦ huber w |row S μ X v - row S μ Y v|)
  have hsr : s ≤ r := le_max_left _ _
  have hwr : 2*w ≤ r := le_max_right _ _
  have hr : 0 < r := by linarith
  have hr₂ : 0 < r^2 := by positivity
  have h := centered_product hx hy hX hY μ (2*w/r)
  have h₁ : 4*w*r * ev S μ (fun i ↦ row S μ X i * row S μ Y i) ≤
      r^2 * quad S μ μ (fun i j ↦ X i j * Y i j) +
      4*w^2 * (quad S μ μ X * quad S μ μ Y) := by
    convert mul_le_mul_of_nonneg_left h hr₂.le using 1 <;> field_simp <;> ring
  have h₂ : s^2 - 2*r*d ≤ 4 * ev S μ (fun i ↦ row S μ X i * row S μ Y i) := by
    have hh : 2*s*(quad S μ μ X + quad S μ μ Y) - 2*r*d - s^2 * (∑ i ∈ S, μ i) ≤
        4 * ev S μ (fun i ↦ row S μ X i * row S μ Y i) := by
      unfold quad d ev
      simp only [mul_add,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      have key := huber_chord hw hsr hwr (nx i hi) (ny i hi)
      linarith only [mul_le_mul_of_nonneg_left key (hn i)]
    change 2*s*s - 2*r*d - _ ≤ _ at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hm (sq_nonneg s)]
  have h₃ : 4*(quad S μ μ X*quad S μ μ Y) ≤ s^2 := by
    unfold s
    linarith only [sq_nonneg (quad S μ μ X - quad S μ μ Y)]
  have h₄ : 0 ≤ w*r*s^2 - w^2*s^2 - r^2*(w*s-w^2) := by
    unfold r
    rcases le_total s (2*w) with h|h
    · rw [max_eq_right h]
      linarith only [sq_nonneg (w*(s-2*w))]
    · rw [max_eq_left h]
      exact le_of_eq (by ring)
  apply nonneg_of_mul_nonneg_right _ hr₂
  change 0 ≤ r^2 * (_ - w*s + 2*w*d + w^2)
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_left h₂ (mul_pos hw hr).le,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg w)]

def gap (x y : ℝ) := max (|x-y|/4) (|x-y| - 0.165)

lemma quarter_chord (x y : ℝ) : huber 0.22 |x-y| ≤ gap x y := by
  unfold huber gap
  split
  next hd =>
    rcases le_total |x-y| 0.22 with h|h
    · refine le_trans ?_ (le_max_left _ _)
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4*0.22)).mpr
      linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))]
    · refine le_trans ?_ (le_max_right _ _)
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4*0.22)).mpr
      linarith only [h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd)]
  next =>
    refine le_trans ?_ (le_max_right _ _)
    linarith

lemma product_floor (hx : ∀ i j, X i j = X j i) (hy : ∀ i j, Y i j = Y j i)
    (hX : Kernel S X) (hY : Kernel S Y) (nx : ∀ i j, 0 ≤ X i j) (ny : ∀ i j, 0 ≤ Y i j)
    (hn : ∀ i, 0 ≤ μ i) (hm : ∑ i ∈ S, μ i ≤ 1) :
    0 ≤ (9/550) * quad S μ μ (fun i j ↦ X i j * Y i j)
      - 0.0036 * (quad S μ μ X + quad S μ μ Y)
      + 0.0072 * ev S μ (fun v ↦ gap (row S μ X v) (row S μ Y v)) + 0.000792 := by
  have h := sharp_product hx hy hX hY
    (fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hn j) (nx i j))
    (fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hn j) (ny i j))
    hn hm (show (0:ℝ) < 0.22 by norm_num)
  have he : ev S μ (fun i ↦ huber 0.22 |row S μ X i - row S μ Y i|) ≤
      ev S μ (fun i ↦ gap (row S μ X i) (row S μ Y i)) :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (quarter_chord ..) (hn i)
  linarith only [h,he]

#print axioms sharp_product

theorem Kernel.remove_second (h : Kernel S X) :
    Kernel S (fun i j ↦ (1 + X i j)^16 - 120 * (X i j)^2) := by
  have h0 := (h.pow 0).scale (show (0 : ℝ) ≤ 1 by norm_num)
  have h1 := (h.pow 1).scale (show (0 : ℝ) ≤ 16 by norm_num)
  have h3 := (h.pow 3).scale (show (0 : ℝ) ≤ 560 by norm_num)
  have h4 := (h.pow 4).scale (show (0 : ℝ) ≤ 1820 by norm_num)
  have h5 := (h.pow 5).scale (show (0 : ℝ) ≤ 4368 by norm_num)
  have h6 := (h.pow 6).scale (show (0 : ℝ) ≤ 8008 by norm_num)
  have h7 := (h.pow 7).scale (show (0 : ℝ) ≤ 11440 by norm_num)
  have h8 := (h.pow 8).scale (show (0 : ℝ) ≤ 12870 by norm_num)
  have h9 := (h.pow 9).scale (show (0 : ℝ) ≤ 11440 by norm_num)
  have h10 := (h.pow 10).scale (show (0 : ℝ) ≤ 8008 by norm_num)
  have h11 := (h.pow 11).scale (show (0 : ℝ) ≤ 4368 by norm_num)
  have h12 := (h.pow 12).scale (show (0 : ℝ) ≤ 1820 by norm_num)
  have h13 := (h.pow 13).scale (show (0 : ℝ) ≤ 560 by norm_num)
  have h14 := (h.pow 14).scale (show (0 : ℝ) ≤ 120 by norm_num)
  have h15 := (h.pow 15).scale (show (0 : ℝ) ≤ 16 by norm_num)
  have h16 := (h.pow 16).scale (show (0 : ℝ) ≤ 1 by norm_num)
  convert (((((((((((((((h0.add h1).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16) using 1
  funext i j
  ring

theorem Kernel.prod (h : Kernel S X) (g : Kernel S Y) : Kernel S (fun i j ↦ X i j * Y i j) :=
  ⟨fun ha ↦ by simpa only [mul_assoc] using h.schur (g.schur ha)⟩

theorem Profile.rest (P : Profile)
    (ha : (0 : ℝ) ≤ P.A) (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D)
    (ha' : P.A' = P.A) (hc : (9/550 : ℝ) ≤ 240 * P.B * (P.w : ℝ)^2)
    (hx : Kernel S X) (hy : Kernel S Y) :
    Kernel S (fun i j ↦ P.basePoly (X i j) (Y i j) +
      0.0072 * X i j * Y i j - (9/550) * (X i j)^2 * (Y i j)^2) := by
  have h₁ := (((hx.add hy).scale hw).remove_second).scale hb
  have h₂ := ((hx.pow 2).add (hy.pow 2)).scale (show 0 ≤ 120*(P.B:ℝ)*(P.w:ℝ)^2 by positivity)
  have h₃ := (hx.pow 0).scale (show 0 ≤ (P.D:ℝ) + 0.0072 by positivity)
  have h₄ := ((hx.pow 2).prod (hy.pow 2)).scale (sub_nonneg.mpr hc)
  convert (((hx.add hy).scale ha).add (((h₁.add h₂).add h₃).prod (hx.prod hy))).add h₄ using 1
  funext i j
  unfold basePoly factor
  rw [ha']
  ring

#print axioms centered_product
#print axioms product_floor
#print axioms Profile.rest
end DiagonalRamseyImpl.Push
