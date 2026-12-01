import PEqualNP.Defs

/- The 11 cubes listed in F (0 and 1 fix a position, 2 leaves it free) cover exactly the table; the kernel checks
all 64 inputs. The cover is the image of F, so it has at most 11 members. -/
namespace L_lib_6047_aux

theorem every (P : (Fin 6 → Bool) → Prop) (h : ∀ b0 b1 b2 b3 b4 b5 : Bool, P ![b0, b1, b2, b3, b4, b5]) (x : Fin 6 → Bool) : P x := by
  have e : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h _ _ _ _ _ _

def F : Fin 11 → Fin 6 → Fin 3 := ![![0, 0, 2, 0, 1, 0], ![0, 1, 1, 0, 1, 2], ![0, 1, 2, 1, 2, 1], ![0, 1, 2, 2, 0, 1], ![1, 0, 1, 2, 1, 2], ![1, 1, 0, 1, 2, 2], ![1, 1, 2, 1, 0, 2], ![1, 2, 1, 0, 2, 0], ![2, 0, 0, 1, 0, 2], ![2, 0, 2, 1, 1, 1], ![2, 1, 0, 0, 0, 0]]

def lhs (x : Fin 6 → Bool) : Prop :=
  Nat.testBit ((686918572 : Nat) + (2137050948 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true

def rhs (x : Fin 6 → Bool) : Prop :=
  ∃ j : Fin 11, ∀ i : Fin 6, F j i = (2 : Fin 3) ∨ F j i = (if x i then 1 else 0)

instance (x : Fin 6 → Bool) : Decidable (lhs x) := by unfold lhs; infer_instance

instance (x : Fin 6 → Bool) : Decidable (rhs x) := by unfold rhs; infer_instance

set_option maxRecDepth 100000 in
theorem table : ∀ b0 b1 b2 b3 b4 b5 : Bool, lhs ![b0, b1, b2, b3, b4, b5] ↔ rhs ![b0, b1, b2, b3, b4, b5] := by
  decide +kernel

theorem main :
let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 11 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((686918572 : Nat) + (2137050948 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨Finset.image F Finset.univ, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro x
    have t : lhs x ↔ rhs x := every (fun y => lhs y ↔ rhs y) table x
    constructor
    · intro h
      obtain ⟨j, hj⟩ := t.mp h
      exact ⟨F j, Finset.mem_image_of_mem F (Finset.mem_univ j), hj⟩
    · rintro ⟨cube, hc, hP⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact t.mpr ⟨j, hP⟩

end L_lib_6047_aux

theorem PEqualNP.Outside.L_lib_6047 :
let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 11 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((686918572 : Nat) + (2137050948 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := L_lib_6047_aux.main
