module
public import Astra.Starting

/- Uniform consequences of new certified sweeps of the two-colour induction. -/
@[expose] public section
namespace DiagonalRamseyImpl.Astra.Direct
open Cert Real Filter

theorem assemble {xs ys : List Line} (h : Covered (ys ++ xs) ys)
    (c : ClosedFamily (family xs)) : ClosedFamily (family (ys ++ xs)) := by
  apply Covered.close
  apply h.append
  intro y hy _
  have hm : y.real ∈ family xs := List.mem_map.mpr ⟨y, hy, rfl⟩
  filter_upwards [c.improve _ hm] with δ hδ
  filter_upwards [hδ] with C hc
  intro n G hf
  apply hc G
  intro z hz
  apply hf
  change z ∈ (ys ++ xs).map Line.real
  rw [List.map_append]
  exact List.mem_append_right _ hz

end DiagonalRamseyImpl.Astra.Direct
