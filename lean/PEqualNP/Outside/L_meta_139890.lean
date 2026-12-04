import PEqualNP.Defs

/- A circuit of 4 gates found by SAT search; the kernel evaluates it on all 64 inputs. -/
namespace L_meta_139890_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [2, 4]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [1, 8]⟩], 9⟩

set_option maxRecDepth 100000 in
theorem evalAll : ∀ x : Fin 6 → Bool, witnessCirc.eval (List.ofFn x) =
    (fun x : Fin 6 → Bool => (10127694840952835276 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

theorem fan : FanInTwo witnessCirc := by
  simp [FanInTwo, witnessCirc]

theorem size : witnessCirc.size ≤ 4 := by
  decide

end L_meta_139890_aux

theorem PEqualNP.Outside.L_meta_139890 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10127694840952835276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨L_meta_139890_aux.witnessCirc, L_meta_139890_aux.fan, L_meta_139890_aux.size, L_meta_139890_aux.evalAll⟩
