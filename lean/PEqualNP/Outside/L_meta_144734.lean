import PEqualNP.Defs

/- A circuit of 4 gates found by SAT search; the kernel evaluates it on all 64 inputs. -/
namespace L_meta_144734_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [1, 8]⟩], 9⟩

set_option maxRecDepth 100000 in
theorem evalAll : ∀ x : Fin 6 → Bool, witnessCirc.eval (List.ofFn x) =
    (fun x : Fin 6 → Bool => (18216212549346315468 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

theorem fan : FanInTwo witnessCirc := by
  simp [FanInTwo, witnessCirc]

theorem size : witnessCirc.size ≤ 4 := by
  decide

end L_meta_144734_aux

theorem PEqualNP.Outside.L_meta_144734 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216212549346315468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨L_meta_144734_aux.witnessCirc, L_meta_144734_aux.fan, L_meta_144734_aux.size, L_meta_144734_aux.evalAll⟩
